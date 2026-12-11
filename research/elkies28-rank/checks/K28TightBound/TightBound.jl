#!/usr/bin/env julia
using LinearAlgebra, Printf, Libdl

const DIM = 15746
const LIMIT = 0x1p300 # bounds every input to each individual DGEMM
const SLAB = 512
const INNER = 1024

Base.@noinline add64(x::Float64, y::Float64) = x + y

function enforce_environment()
    Sys.iswindows() && Sys.ARCH == :x86_64 || error("expected native Windows x86-64")
    Threads.nthreads() == 1 || error("set JULIA_NUM_THREADS=1")
    Base.JLOptions().fast_math != 1 || error("fast math is not permitted")
    config = BLAS.get_config()
    lib = only(config.loaded_libs)
    occursin("libopenblas", lowercase(lib.libname)) && lib.interface == :ilp64 ||
        error("expected sole ILP64 OpenBLAS backend")
    !Base.get_zero_subnormals() || error("Julia flush-to-zero detected")
    add64(nextfloat(0.0), nextfloat(0.0)) == reinterpret(Float64, UInt64(2)) ||
        error("Julia gradual underflow check failed")
    add64(1.0,0x1p-53) == 1.0 && add64(1.0,0x1.8p-52) == 0x1.0000000000002p0 ||
        error("Julia round-to-nearest check failed")
    nthreads = parse(Int, get(ENV, "K28_BLAS_THREADS", "8"))
    1 <= nthreads <= 8 || error("invalid K28_BLAS_THREADS")
    BLAS.set_num_threads(nthreads)
    @printf("JULIA=%s BLAS=%s THREADS=%d NATIVE=%s\n",
            VERSION, config, BLAS.get_num_threads(), Sys.KERNEL)
    openblas_version = Libdl.dlsym(lib.handle, :openblas_get_config64_)
    openblas_kernel = Libdl.dlsym(lib.handle, :openblas_get_corename64_)
    println("OPENBLAS_BUILD=", unsafe_string(ccall(openblas_version, Cstring, ())))
    println("OPENBLAS_KERNEL=", unsafe_string(ccall(openblas_kernel, Cstring, ())))
    flush(stdout)
end

function read_dense!(D, path, inverseperm)
    n = size(D, 1)
    fill!(D, 0.0)
    nnz = 0
    open(path) do io
        parse.(Int, split(readline(io))) == [n,n] || error("wrong core dimensions")
        for i in 1:n
            fields = split(readline(io))
            !isempty(fields) || error("empty row")
            width = parse(Int, fields[1])
            0 <= width <= n && length(fields) == 2width + 1 || error("bad row width")
            last = 0
            ip = inverseperm[i]
            for k in 1:width
                j = parse(Int, fields[2k]) + 1
                x = parse(Int64, fields[2k + 1])
                1 <= j <= n && last < j && x != 0 || error("bad sparse entry")
                -(Int64(1)<<53) <= x <= Int64(1)<<53 || error("integer conversion not guaranteed exact")
                D[ip,j] = Float64(x)
                last = j
            end
            nnz += width
        end
        eof(io) || error("trailing core data")
    end
    nnz == 11987260 || error("unexpected nonzero count")
    nnz
end

function read_divisor(path)
    open(path) do io
        split(readline(io)) == ["K28ROWORDER2", "149155", "92638", "4", "9954"] ||
            error("wrong primitive row-order certificate header")
        d = parse(BigInt, strip(readline(io)); base=16)
        d > 0 || error("nonpositive denominator")
        println("ROW4_DENOMINATOR_BITS=", ndigits(d; base=2))
        return d
    end
end

function inverse_candidates!(D)
    n = size(D,1)
    F = lu!(D; check=false)
    issuccess(F) || error("LU did not produce a nonsingular candidate")
    p = F.p
    sort(p) == collect(1:n) || error("invalid pivot permutation")
    S = Matrix(F.L)
    T = Matrix(F.U)
    # In-place inversion, with exact opposite triangles and unit diagonal already
    # set by Matrix(F.L), Matrix(F.U); explicit triangle/diagonal checking follows.
    LAPACK.trtri!('L', 'U', S)
    LAPACK.trtri!('U', 'N', T)
    for i in 1:n
        S[i,i] = 1.0
    end
    return invperm(p), S, T
end

# These operations are always on nonnegative binary64 numbers. f+ uses the
# next exact bit pattern (thus +Inf/NaN is subsequently rejected). Skipping
# structural zeros avoids injecting a subnormal on each all-zero operation.
@inline function up(f::Float64)
    reinterpret(Float64, reinterpret(UInt64, f) + UInt64(1))
end

# All inputs are validated before using this; x is finite and nonnegative.
function absweighted!(r, M, x)
    size(M,1) == length(r) && size(M,2) == length(x) || error("bad shape")
    @inbounds for j in axes(M,2)
        xj = x[j]
        @simd for i in axes(M,1)
            a = abs(M[i,j])
            r[i] = ifelse(iszero(a) | iszero(xj), r[i], up(r[i] + up(a*xj)))
        end
    end
    all(t -> isfinite(t) && 0.0 <= t <= LIMIT, r) || error("absolute budget overflow")
    return r
end

function check_factors(A, S, T)
    n = size(A, 1)
    1 <= n <= DIM && size(A) == size(S) == size(T) == (n,n) || error("bad shape")
    all(x -> isfinite(x) && abs(x) <= LIMIT, A) || error("invalid A")
    for j in 1:n
        @inbounds for i in 1:n
            s, t = S[i,j], T[i,j]
            isfinite(s) && isfinite(t) && abs(s) <= LIMIT && abs(t) <= LIMIT ||
                error("invalid factor at ($i,$j)")
            (i < j && !iszero(s) || i > j && !iszero(t)) && error("nontriangular factor")
        end
        S[j,j] == 1.0 || error("S diagonal is not unit at $j")
        !iszero(T[j,j]) || error("T diagonal is zero at $j")
    end
    n
end

function chunk_grid(A, T, e)
    all(isinteger, A) || error("exact chunk path needs integral A")
    a = absweighted!(zeros(length(e)), A, e)
    ea = exponent(max(1.0, maximum(a))) + 1
    width = 51 - ea
    width >= 1 || error("integral A too large for exact chunk products")
    ehi = min(0, exponent(maximum(abs, T)) + 1 - width)
    elo = ehi - 1 - width
    -900 <= elo && exponent(maximum(abs, T)) + 1 - width <= 0 ||
        error("T magnitude too large or small for exact chunk grids")
    return (; a, width, ehi, elo)
end

function chunk_columns!(H, L, T, J, j1, ehi, elo)
    hi_scale, lo_scale = ldexp(1.0,-ehi), ldexp(1.0,-elo)
    hi_grid = ldexp(1.0,ehi)
    @inbounds for (col,j) in enumerate(J)
        @simd for i in 1:j1
            x = T[i,j]
            h = round(x*hi_scale)
            H[i,col] = h
            L[i,col] = round((x-h*hi_grid)*lo_scale)
        end
    end
end

function product_budgets(A,S,T; slab=SLAB, inner=INNER, report=true)
    n = check_factors(A, S, T)
    1 <= slab && 1 <= inner || error("invalid block sizes")
    e = ones(n)
    grid = chunk_grid(A, T, e)
    eta = ldexp(1.0, grid.elo-1)
    sa = absweighted!(zeros(n), S, grid.a)
    s = absweighted!(zeros(n), S, e)
    report && @printf("EXACT_CHUNKS width=%d ehi=%d elo=%d eta=%.10g A_ROW_MAX=%.10g ABS_SA_ROWS_MAX=%.10g ABS_S_ROWS_MAX=%.10g\n",
                      grid.width, grid.ehi, grid.elo, eta, maximum(grid.a), maximum(sa), maximum(s))
    flush(stdout)
    H0, L0, B0, B1, C0, C1 = ntuple(_ -> Matrix{Float64}(undef, n, slab), 6)
    b, r = zeros(n), zeros(n)
    hi_grid, lo_grid = ldexp(1.0, grid.ehi), ldexp(1.0, grid.elo)
    for j0 in 1:slab:n
        j1 = min(j0+slab-1, n)
        J = j0:j1
        K = 1:length(J)
        B, Bl, C, D = view(B0,:,K), view(B1,:,K), view(C0,:,K), view(C1,:,K)
        H, L = view(H0,1:j1,K), view(L0,1:j1,K)
        chunk_columns!(H,L,T,J,j1,grid.ehi,grid.elo)
        BLAS.gemm!('N', 'N', 1.0, view(A,:,1:j1), H, 0.0, B)
        BLAS.gemm!('N', 'N', 1.0, view(A,:,1:j1), L, 0.0, Bl)
        @inbounds for col in K
            @simd for i in 1:n
                B[i,col] = B[i,col]*hi_grid + Bl[i,col]*lo_grid
            end
        end
        all(x -> isfinite(x) && abs(x) <= LIMIT, B) || error("invalid rounded AT")
        absweighted!(b, B, view(e,K))
        BLAS.gemm!('N', 'N', 1.0, view(S,:,1:min(inner,n)), view(B,1:min(inner,n),:), 0.0, C)
        for i0 in (1+inner):inner:n
            I0 = i0:min(i0+inner-1,n)
            BLAS.gemm!('N', 'N', 1.0, view(S,:,I0), view(B,I0,:), 0.0, D)
            @inbounds for col in K
                @simd for i in 1:n
                    C[i,col] += D[i,col]
                end
            end
        end
        all(isfinite, C) || error("invalid rounded S(AT)")
        @inbounds for j in J
            col = j-j0+1
            C[j,col] = up(abs(C[j,col]-1.0))
            @simd for i in 1:n
                ax = abs(C[i,col])
                r[i] = ifelse(iszero(ax), r[i], up(r[i] + ax))
            end
        end
        if report && (j1 % (4slab) == 0 || j1 == n)
            @printf("PRODUCT_COLS=%d ROUND_RESIDUAL_MAX=%.12g RSS_MIB=%.1f\n", j1, maximum(r), Sys.maxrss()/2.0^20)
            flush(stdout)
        end
    end
    all(isfinite,r) || error("residual overflow")
    h = absweighted!(zeros(n), S, b)
    groups = cld(n,inner)
    k = 4min(inner,n) + 32 + groups
    kabs = 4n + 33groups
    return (; n, sa, s, h, r, eta, k, kabs)
end

# Return x = m*2^e with m an odd positive integer, from binary64 bits.
function dyadic_parts(x::Float64)
    isfinite(x) && x != 0.0 || error("invalid diagonal")
    bits = reinterpret(UInt64,abs(x))
    fr = bits & ((UInt64(1)<<52)-1)
    eb = Int(bits>>52)
    m, e = eb == 0 ? (fr, -1074) : (fr | (UInt64(1)<<52), eb-1075)
    z = trailing_zeros(m)
    return (m>>z, e+z)
end

function exact_quotient_bound(delta, T, d, exponent)
    n = size(T,1)
    a = Rational{BigInt}(delta)
    b = denominator(a)
    be = ndigits(b; base=2)-1
    b == BigInt(1)<<be || error("non-dyadic residual endpoint")
    parts = [dyadic_parts(T[i,i]) for i in 1:n]
    shift = n*be + sum(last, parts)
    num = (b+numerator(a))^n
    den = d * prod(p -> BigInt(first(p)), parts)
    if shift >= 0
        den <<= shift
    else
        num <<= -shift
    end
    return (num < (den<<exponent), div(num,den))
end

# Positive residual expressions use MPFR RNDU. For the decision we use the
# resulting exact dyadic endpoint and exact mantissa products in BigInt.
function certify(budgets, T, d::BigInt; exponent=21, report=true)
    (; n, sa, s, h, r, eta, k, kabs) = budgets
    d > 0 && exponent >= 0 || error("bad comparison threshold")
    setprecision(BigFloat, 256) do
        setrounding(BigFloat, RoundUp) do
            u = BigFloat(0x1p-53)
            w = BigFloat(nextfloat(0.0))
            # k*u and 1-k*u are exactly representable at this precision.
            k*u < BigFloat(0.5) || error("too many dot operations")
            gamma = (k*u)/(1-k*u)
            mu = 2kabs*n*w
            tail = BigFloat(eta)*n
            rho = u/(1-u)
            psi = n*w/(1-u)
            stage1(i) = tail*BigFloat(sa[i]) + rho*BigFloat(h[i]) + psi*BigFloat(s[i])
            extra = hasproperty(budgets,:stage2_extra) ? budgets.stage2_extra : zeros(n)
            stage2(i) = gamma*BigFloat(h[i]) + mu + BigFloat(extra[i])
            delta = maximum(BigFloat(r[i]) + stage1(i) + stage2(i) for i in 1:n)
            detnum_hi = (1+delta)^n
            t_lo, rhs_lo = setrounding(BigFloat, RoundDown) do
                t_lo = prod(BigFloat(abs(T[i,i])) for i in 1:n)
                rhs_lo = t_lo * BigFloat(d << exponent)
                (t_lo, rhs_lo)
            end
            rhs_lo > 0 || error("nonpositive rounded comparison denominator")
            passed, q_floor = exact_quotient_bound(delta, T, d, exponent)
            ratio_hi = detnum_hi / rhs_lo
            q_hi = ratio_hi*BigFloat(BigInt(1)<<exponent)
            q_floor <= floor(BigInt, q_hi) || error("dyadic bound conflicts with directed MPFR bound")
            (detnum_hi >= rhs_lo || passed) || error("dyadic comparison conflicts with directed MPFR bound")
            if report
                @printf("RND_RESIDUAL_MAX=%.16g ABS_S_AT_ROUNDED_ROWS_MAX=%.16g GAMMA=%.18g\n",
                        maximum(r), maximum(h), gamma)
                @printf("STAGE1_MAX=%.18g STAGE2_MAX=%.18g\n",maximum(stage1,1:n),maximum(stage2,1:n))
                @printf("DELTA_UPPER=%.18g DETNUM_UPPER=%.18g RHS_LOWER=%.18g\n",delta,detnum_hi,rhs_lo)
                @printf("DET_OVER_D2POW_UPPER=%.18g DET_OVER_D_UPPER=%.18g\n",ratio_hi,q_hi)
                delta < 1 && println("DET_TRANSFORM_NONSINGULAR")
                q_floor > 0 || error("nonpositive quotient bound contradicts external input premises")
                println("DET_QUOTIENT_UPPER_HEX=", string(q_floor; base=16))
                println(passed ? "STRICT_BOUND_CERTIFIED" : "STRICT_BOUND_NOT_CERTIFIED")
                flush(stdout)
            end
            return (; passed, delta, detnum_hi, t_lo, rhs_lo, ratio_hi, q_floor)
        end
    end
end

function main(core, cert; budgets_func=product_budgets)
    enforce_environment()
    # Structural and exact arithmetic checks, rather than external file hashes.
    d = read_divisor(cert)
    D = Matrix{Float64}(undef, DIM, DIM)
    elapsed = @elapsed read_dense!(D, core, 1:DIM)
    @printf("CORE_PARSED seconds=%.3f\n", elapsed); flush(stdout)
    elapsed = @elapsed p_inv, S, T = inverse_candidates!(D)
    @printf("TRIANGULAR_CANDIDATES seconds=%.3f RSS_MIB=%.1f\n",elapsed,Sys.maxrss()/2.0^20); flush(stdout)
    read_dense!(D, core, p_inv)
    # Structural and exact arithmetic checks, rather than external file hashes.
    elapsed = @elapsed budgets = budgets_func(D, S, T)
    @printf("PRODUCTS_COMPLETE seconds=%.3f RSS_MIB=%.1f\n", elapsed,Sys.maxrss()/2.0^20)
    decision = certify(budgets, T, d)
    decision.delta < 1 || error("nonsingularity not certified")
    decision.passed || error("target not isolated")
end

if abspath(PROGRAM_FILE) == @__FILE__
    length(ARGS) == 2 || error("usage: julia TightBound.jl CORE CERT")
    main(ARGS...)
end
