using Test, Random
include("ExactProducts.jl")
enforce_environment()

quiet(A, S, T; slab=1) = exact_product_budgets(A, S, T; slab, inner=2, report=false)
strict(b, T, d, exponent=1) = certify(b, T, BigInt(d); exponent, report=false)
exact(x) = Rational{BigInt}(x)

@testset "good, strict boundary, tampered triangles and diagonal" begin
    A = [2.0 1.0; 2.0 3.0]
    S = [1.0 0.0; -1.0 1.0]
    T = [0.5 -0.25; 0.0 0.5]
    b = quiet(A,S,T)
    @test strict(b,T,3).passed   # 4 < 3*2
    @test !strict(b,T,2).passed  # 4 is NOT strictly below 2*2
    @test !strict(b,T,1).passed
    T_bad = copy(T); T_bad[2,2] = 0.25
    bad = strict(quiet(A,S,T_bad),T_bad,3)
    @test bad.delta >= 0.5
    @test !bad.passed
    T_bad[2,2] = 0.0
    @test_throws ErrorException quiet(A,S,T_bad)
    T_bad[2,2] = Inf
    @test_throws ErrorException quiet(A,S,T_bad)
    S_bad = copy(S); S_bad[2,2] = nextfloat(1.0)
    @test_throws ErrorException quiet(A,S_bad,T)
    S_bad[2,2] = 1.0; S_bad[1,2] = nextfloat(0.0)
    @test_throws ErrorException quiet(A,S_bad,T)
end

@testset "strict comparison and adverse huge integer conversion" begin
    # Synthetic exact residual isolates the final strict comparison from DGEMM.
    b = (; n=1, sa=[0.0], s=[0.0], h=[0.0], r=[0.0], eta=0.0, k=0, kabs=0)
    T = fill(0x1p-21,1,1)
    @test !strict(b,T,1,21).passed
    @test strict(b,T,2,21).passed
    # 3*2^-360*d*2^21 < 1 mathematically, but incorrectly rounding RHS up crosses 1.
    T[1,1] = 3*0x1p-360
    d = (BigInt(1)<<339) ÷ 3
    @test exact(T[1,1])*(d<<21) < 1
    @test !strict(b,T,d,21).passed
    wrong = setprecision(BigFloat,256) do
        setrounding(BigFloat,RoundUp) do
            BigFloat(T[1,1])*BigFloat(d << 21)
        end
    end
    @test wrong > 1
end

@testset "exact-rational oracle for dyadic products" begin
    rng = MersenneTwister(1666)
    for n in 1:9, repeat in 1:4
        A = Float64.(rand(rng,-8:8,n,n)[randperm(rng,n),:])
        S = Matrix(UnitLowerTriangular(randn(rng,n,n)))
        T = Matrix(UpperTriangular(randn(rng,n,n)))
        repeat == 1 && n > 1 && (T[1,2] = nextfloat(0.0))
        E = exact.(S) * exact.(A) * exact.(T) - I
        exactdelta = maximum(sum(abs,E; dims=2))
        exactprod = prod(abs,diag(exact.(T)))
        for budget in (exact_product_budgets, product_budgets)
            b = strict(budget(A,S,T; slab=max(1,n÷2),inner=2,report=false),T,1)
            @test exact(b.delta) >= exactdelta
            @test exact(b.t_lo) <= exactprod
            @test exact(b.detnum_hi) >= (1+exactdelta)^n
            @test b.q_floor == floor(BigInt,(1+exact(b.delta))^n/exactprod)
        end
    end
end

@testset "exact diagonal mantissa decoding" begin
    for x in (nextfloat(0.0),-nextfloat(0.0),prevfloat(floatmin(Float64)),
              floatmin(Float64),1.0,-0x1.3ep20,floatmax(Float64))
        m,e = dyadic_parts(x)
        @test isodd(m)
        @test exact(abs(x)) == BigInt(m)*(BigInt(2)//BigInt(1))^e
    end
    @test_throws ErrorException dyadic_parts(0.0)
    @test_throws ErrorException dyadic_parts(Inf)
end
