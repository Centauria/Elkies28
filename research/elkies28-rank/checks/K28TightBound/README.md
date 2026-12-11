# K28 native direct determinant upper bound

Two Windows x86-64 Julia verifiers take the authenticated signed `15746×15746` core and the existing primitive row-4 certificate. **`ExactProducts.jl` is the preferred replay**: the DGEMMs in *both* product stages have exact binary64 integer arithmetic. `TightBound.jl` is the faster corroborating route: first-stage exact integer DGEMMs and second-stage IEEE-rounded blocked DGEMMs. Both use an exact final BigInt comparison. No CRT, PARI, GRH, or class-group identification enters the numerical argument. Neither verifier independently replays the unit-pivot reduction, the original row-order identity, or the original two-primary computation.

## Native replay

Run from the workspace root in PowerShell, using the Julia installation (not a harness interpreter). Supply the two private files from the already checked input bundle, or pass equivalent paths:

```powershell
$env:JULIA_NUM_THREADS = '1'
$env:K28_BLAS_THREADS = '8'
$core = 'PATH-TO-VERIFIED-REDUCTION/core.sparse'
$witness = 'PATH-TO-VERIFIED-PRIMITIVE-WITNESS/dixon-extra4-full.cert'
$juliaDir = 'research/elkies28-rank/checks/K28TightBound'
julia --startup-file=no --math-mode=ieee "$juliaDir/ExactProducts.jl" $core $witness
```

For the corroborating verifier use `TightBound.jl` in the same command. For the small exact-rational, strict-equality and tampering tests, set `K28_BLAS_THREADS=1` and run `test_tightbound.jl` with no arguments. No Python is used. The verifiers do not write files or mutate their input. Both validate the sparse core as it is read and validate the denominator header. The [end-to-end driver](../K28GlobalIndex/ReplayNativeIndex.py) supplies the same regenerated core and exact witness and checks hashes before and after use; a standalone caller must supply that verified pair and not concurrently modify it. Their successful receipt includes the stable `DET_QUOTIENT_UPPER_HEX=` marker (integer floor of the numerical upper bound; it bounds the actual quotient **when the quotient is an integer**), `DET_TRANSFORM_NONSINGULAR` when applicable, and `STRICT_BOUND_CERTIFIED` when the rational upper endpoint is *strictly* below `2^21`.

## Proof of the numerical comparison

Let `A` be the exact integer core, and `P` be the checked permutation. The LU and `trtri!` computations **only propose** binary64 `S,T`; no claim about their numerical accuracy is required. The checker validates triangular shapes, finite entries, exact unit diagonal for `S`, and exact nonzero diagonal for `T`. Thus `|det(S P A T)|=|det A| ∏ᵢ|Tᵢᵢ|` exactly. If `δ≥‖S(PA)T−I‖∞`, row Euclidean norms of `S(PA)T` are at most `1+δ`, by the row 1-norm; Hadamard gives `|det A|≤(1+δ)^n/∏ᵢ|Tᵢᵢ|`. Also `δ<1` implies nonsingularity (if `(I+E)x=0` then `‖x‖∞≤δ‖x‖∞`).

**Arithmetic assumptions.** Native Julia x86-64 binary64 is IEEE 754 round-to-nearest, ties-to-even, with gradual underflow, no unsafe reassociation or reduced precision (the checker probes the Julia thread and rejects fast-math). Float64 inputs denote the *exact* dyadics encoded by their bits; the parser checks integer-to-binary64 conversion. For DGEMM the back end is OpenBLAS's ordinary binary64 dot/partial-sum algorithm: each indexed product contributes once, and partials are summed, optionally using FMA, with the specified `α,β` in `{0,1}`. The exact variant needs only these structural semantics: all operands and intermediate results in the DGEMMs are range-bounded integers, so their arithmetic is exact irrespective of sum order, FMA, and even FTZ/DAZ or rounding-mode differences on BLAS workers. It makes no assumption about rounded GEPP or triangular inverse accuracy. The rounded corroborating variant additionally assumes RN and gradual underflow on the BLAS workers as detailed below. BigFloat endpoint bounds use MPFR RNDU; the decisive strict comparison uses exact GMP-backed BigInt. Printed decimal representations are diagnostics, not input to any decision.

**First product, common to both.** Write `M=PA`. Set `‖M‖∞ < 2^a`, with `a` extracted from an upper bound on the max absolute row sum. Set `w=51−a`, and take the grid `2^e` such that `max|Tᵢⱼ|<2^(e+w)` (`e≤0`). For each exact dyadic `t`, take `h = round(t·2^(−e))`, then `l=round((t−h·2^e)·2^(−f))`, with `f=e−1−w`. Both chunks are exact integers with absolute values at most `2^w`. Multiplying by the powers of two and storing each integral chunk is exact except for the intentional integer rounding. The residual subtraction for a nonzero chunk is exact by Sterbenz (the rounded same-sign nonzero value is within a factor of 2); if the rounded chunk is zero the subtraction is trivial. The discarded tail has magnitude at most `η=2^(f−1)`. For each of the integer dot products `Mh` and `Ml`, every product and every partial sum has magnitude at most `2^a 2^w=2^51`. Consequently the DGEMM results are exact integer dots. Triangular zero entries allow exact truncation of the inner range to the last column of each slab. Both output rescalings are exact (checked normal range); a single binary64 addition produces the stored `B` slab.

For an exact sum `X` of the two rescaled integer dots, `B=fl(X)` gives `|B−X|≤u|X|+ω≤u(|B|+|B−X|)+ω`, where `u=2^−53`, `ω=2^−1074`. Define row vectors (componentwise upper bounds) `s≥|S|·1`, `sa≥|S|·(|M|·1)`, `b≥|B|·1`, and `h≥|S|·b`. The error `S(MT−B)` has absolute row sums bounded by

```
stage1[i] = n η sa[i] + (u/(1−u)) h[i] + (n ω/(1−u)) s[i].
```

Every stored nonnegative absolute row bound uses `nextfloat(fl(·))` on positive multiplications/additions, with zeros skipped if exact; inputs and bound magnitudes are checked finite and small enough to prevent overflow before each check (each factor is at most `2^300`, and dimensions at most 15,746).

**Exact second product (`ExactProducts.jl`).** For each of `S` and the stored `B` slab take three chunks of width 18 by the same iterative method, on three grids separated by 19 binary exponent positions. The integer chunk magnitudes are at most `2^18`. Multiplying the three chunk pairs as a convolution gives five integer coefficient matrices; there are at most three pairs on each coefficient diagonal. Every integer product, partial, and accumulation into a previously computed partial is bounded by `3 n 2^36<2^52`, so all nine DGEMMs, including accumulation across slabs, are exact. Entries above the active `S` column block are exact zero and can be skipped. The five power-of-two rescalings are individually exact with checked exponents. Interval addition/subtraction computes a two-sided enclosure of each entry of `S̃B̃−I`, where tildes denote each exact sum of retained chunks. The interval operations apply `prevfloat`/`nextfloat` after each rounded sum/subtraction and do not assume exact cancellation. Its row upper bound is `r`.

Let the per-entry tail bound for `S` be `σ`, and let `τ` be the sum over output slabs of (slab width times the per-entry tail bound for that slab of `B`). Then `‖B−B̃‖∞≤τ` and, row by row,

```
S B − S̃ B̃ = (S−S̃) B + S̃ (B−B̃),
stage2[i] = σ sum(b) + (s[i]+n σ) τ.
```

The verifier computes upper bounds for these nonnegative expressions. `δ` is the largest joint row bound `r[i]+stage1[i]+stage2[i]`, rounded upwards.

**Rounded second product (`TightBound.jl`).** Within blocks of at most `m=1024` inner positions, an ordinary OpenBLAS multiply/FMA and partial-sum tree is assumed: each product contributes once, with at most `4m+32` rounded nodes per dot (hence also per contribution path). Accumulating `g=ceil(n/m)` block results adds at most `g` nodes per path. This conservative model allows arbitrary binary reduction order, a multiply/add per contribution, zero initialization, and extra combination of partials, but rules out non-dot algorithms and reduced precision. Each finite raw input is bounded by `2^300`; any absolute partial dot is below `n·2^600` up to the small rounding amplification, giving ample exponent headroom. Under RN and gradual underflow with local errors `≤u·|exact op|+ω`, the path bound `k=4m+32+g` gives `γ=ku/(1−ku)` times each dot's absolute-term sum; underflow contributions from at most `4n+33g` nodes per full output are amplified by less than 2. Therefore `stage2[i] = γ h[i]+ 2n(4n+33g)ω`. Here `r` is the upward row sum of deviations of the stored products from `I` (with a directed step on the diagonal subtraction). The exact variant independently avoids this rounded BLAS model.

**Final integer decision.** If the MPFR-upward residual endpoint is `a/2^b`, its exact numerator factor is `(2^b+a)^n`. Each `|Tᵢᵢ|` is decoded directly into positive odd mantissa and binary exponent. The divisor `d` is parsed from hexadecimal into a BigInt. After aligning binary exponents the comparison to `d·2^21`, and the reported integer floor, use exact integers. For an independent sanity check the printed MPFR version makes `(1+δ)^n` upward and `d 2^21 ∏|Tᵢᵢ|` downward, including conversion of the large `d`: rounding `d` *upward* there would not justify a strict inequality.

## From the minor to the global lattice index

The numerical assertion is `|det CORE|<d·2^21`. Existing checked unit pivots give `|det CORE|=|det B_original|` for the specified maximal minor. The independently replayed primitive original row-4 relation means its class has additive order exactly `d` modulo the lattice of that minor. The augmented lattice thus has index `|det CORE|/d`, a positive integer. The full original row lattice contains the augmented one, so its index divides that integer. The checked binary nullity gives a surjection of the full quotient onto `(ZMod 2)^20`, so `2^20` divides the full index. Strictness forces equality, makes the reduction an isomorphism, and excludes every odd factor. This is an external arithmetic deduction; the scripts do not create a Lean theorem or identify any ideal class group.
