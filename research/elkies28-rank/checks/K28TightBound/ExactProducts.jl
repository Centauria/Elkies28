#!/usr/bin/env julia
# Corroborating variant: every dot product in both stages is exact integer
# arithmetic transported by DGEMM, not a rounded DGEMM error estimate.
include("TightBound.jl")

const CHUNK_WIDTH = 18
const CHUNK_STEP = CHUNK_WIDTH + 1

function three_grid(M)
    e = exponent(max(1.0,maximum(abs,M)))+1-CHUNK_WIDTH
    -850 <= e <= 0 || error("matrix does not fit second-product three-chunk range")
    (e,e-CHUNK_STEP,e-2CHUNK_STEP)
end

function chunks3!(D0,D1,D2,M,exps)
    e0,e1,e2 = exps
    a0,a1,a2 = ldexp(1.0,-e0),ldexp(1.0,-e1),ldexp(1.0,-e2)
    g0,g1 = ldexp(1.0,e0),ldexp(1.0,e1)
    @inbounds for j in axes(M,2)
        @simd for i in axes(M,1)
            x = M[i,j]
            q0 = round(x*a0)
            x1 = x-q0*g0
            q1 = round(x1*a1)
            x2 = x1-q1*g1
            q2 = round(x2*a2)
            D0[i,j],D1[i,j],D2[i,j] = q0,q1,q2
        end
    end
end

@inline above(x::Float64) = reinterpret(Float64, reinterpret(UInt64,x) +
    ifelse(x < 0.0, typemax(UInt64), UInt64(1)))
@inline below(x::Float64) = -above(-x)
# Canonicalize signed zeros before stepping: above(-0.0) must be positive.
@inline rup(x::Float64) = ifelse(iszero(x), nextfloat(0.0), above(x))
@inline rdn(x::Float64) = -rup(-x)

function interval_residual!(r, Q, J, e0)
    G = ntuple(i -> ldexp(1.0,e0-(i-1)*CHUNK_STEP),5)
    R0,R1,R2,R3,R4 = Q
    @inbounds for (col,j) in enumerate(J)
        @simd for i in eachindex(r)
            # Each multiplication below is an exact range-safe binary scaling.
            init = R0[i,col]*G[1]
            a = R1[i,col]*G[2]
            b = R2[i,col]*G[3]
            c = R3[i,col]*G[4]
            d = R4[i,col]*G[5]
            diag = Float64(i == j)
            lo = rdn(rdn(rdn(rdn(rdn(init+a)+b)+c)+d)-diag)
            hi = rup(rup(rup(rup(rup(init+a)+b)+c)+d)-diag)
            v = max(abs(lo),abs(hi))
            r[i] = up(r[i]+v)
        end
    end
end

function exact_product_budgets(A,S,T; slab=SLAB, inner=INNER, report=true)
    n = check_factors(A,S,T)
    1 <= slab <= DIM && 1 <= inner <= DIM || error("invalid block sizes")
    3*BigInt(n)*(BigInt(1)<<(2CHUNK_WIDTH)) <= BigInt(1)<<52 ||
        error("second-product integer partials may exceed exact binary64 range")
    e = ones(n)
    grid = chunk_grid(A,T,e)
    eta = ldexp(1.0,grid.elo-1)
    sa = absweighted!(zeros(n),S,grid.a)
    s = absweighted!(zeros(n),S,e)
    sexes = three_grid(S)
    se = ldexp(1.0,sexes[3]-1)
    report && @printf("EXACT_CHUNKS width=%d ehi=%d elo=%d eta=%.10g A_ROW_MAX=%.10g ABS_SA_ROWS_MAX=%.10g ABS_S_ROWS_MAX=%.10g\n",
                      grid.width,grid.ehi,grid.elo,eta,maximum(grid.a),maximum(sa),maximum(s))
    report && println("EXACT_SECOND_CHUNK_BITS=",CHUNK_WIDTH," S_GRIDS=",sexes)
    flush(stdout)
    H0,L0,B0,B1 = ntuple(_ -> Matrix{Float64}(undef,n,slab),4)
    BC = ntuple(_ -> Matrix{Float64}(undef,n,slab),3)
    SC = ntuple(_ -> Matrix{Float64}(undef,n,inner),3)
    Q0 = ntuple(_ -> zeros(n,slab),5)
    b,r = zeros(n),zeros(n)
    beta_tail = 0.0
    hi_grid,lo_grid = ldexp(1.0,grid.ehi),ldexp(1.0,grid.elo)
    for j0 in 1:slab:n
        j1 = min(j0+slab-1,n)
        J = j0:j1
        K = 1:length(J)
        B,Bl = view(B0,:,K),view(B1,:,K)
        H,L = view(H0,1:j1,K),view(L0,1:j1,K)
        chunk_columns!(H,L,T,J,j1,grid.ehi,grid.elo)
        BLAS.gemm!('N','N',1.0,view(A,:,1:j1),H,0.0,B)
        BLAS.gemm!('N','N',1.0,view(A,:,1:j1),L,0.0,Bl)
        @inbounds for j in K
            @simd for i in 1:n
                B[i,j] = B[i,j]*hi_grid+Bl[i,j]*lo_grid
            end
        end
        all(x -> isfinite(x) && abs(x) <= LIMIT, B) || error("invalid rounded AT")
        absweighted!(b,B,view(e,K))
        bexes = three_grid(B)
        sexes[3]+bexes[3] >= -900 || error("unsafe second-product recombination scaling")
        beta_tail = up(beta_tail + length(J)*ldexp(1.0,bexes[3]-1))
        BX = map(X -> view(X,:,K),BC)
        chunks3!(BX...,B,bexes)
        Q = map(X -> fill!(view(X,:,K),0.0),Q0)
        for i0 in 1:inner:n
            I = i0:min(i0+inner-1,n)
            U = i0:n  # S has exact zeros above this block.
            K2 = 1:length(I)
            SX = map(X -> view(X,U,K2),SC)
            chunks3!(SX...,view(S,U,I),sexes)
            for ell in 1:3, m in 1:3
                # β=1 adds to the exact integer convolution partial. For any
                # exponent digit, at most three n-term products contribute.
                BLAS.gemm!('N','N',1.0,SX[ell],view(BX[m],I,:),1.0,view(Q[ell+m-1],U,:))
            end
        end
        interval_residual!(r,Q,J,sexes[1]+bexes[1])
        if report && (j1 % (4slab) == 0 || j1 == n)
            @printf("EXACT_PRODUCT_COLS=%d INTERVAL_RESIDUAL_MAX=%.12g RSS_MIB=%.1f\n",j1,maximum(r),Sys.maxrss()/2.0^20)
            flush(stdout)
        end
    end
    all(isfinite,r) || error("residual overflow")
    btot = foldl((acc,v)->up(acc+v),b;init=0.0)
    stage2_extra = [up(up(se*btot)+up(up(si+n*se)*beta_tail)) for si in s]
    all(isfinite,stage2_extra) || error("second-product tail overflow")
    h = absweighted!(zeros(n),S,b)
    return (; n,sa,s,h,r,eta,k=0,kabs=0,stage2_extra)
end

if abspath(PROGRAM_FILE) == @__FILE__
    length(ARGS) == 2 || error("usage: julia ExactProducts.jl CORE CERT")
    main(ARGS...;budgets_func=exact_product_budgets)
end
