# Unconditional ordinary K28 class-number bound (not its value)

The certificate proves the following for the **ordinary** ideal class group of the genuine maximal order, without GRH or a relation/generation matrix:

- No nontorsion unit has `max_i |log_2 |sigma_i(u)|| <= 2304`.
- The usual regulator (delete one embedding row, use natural logs) is `> 1895502`.
- `Res_{s=1} zeta_K(s) < 5239885026954618 / 4398046511104 < 1192`.
- Hence `h_K <= 87045475890263265264460557361452463324716148783601812213883729373`.

This is a bounded result, **not** an isolation of `h_K`. In particular it is nowhere near `h_K < 2^22`. The discrete replay uses integer and rational arithmetic only; the geometric and analytic bridges below are classical mathematics, not new kernel-checked Lean theorems.

## Replay

Run [replay.sh](<replay.sh>) from the repository root with Bash and Python 3.12 or later (standard library only; **no `-O`**):

```bash
./research/elkies28-rank/checks/K28ActualClassNumber/replay.sh
```

The launcher defaults to `python3`; set `PYTHON` to the path of a different interpreter if needed. On Windows without Bash, use [replay.py](<replay.py>) directly:

```powershell
$p = uv python find 3.12 --no-project
& $p -B research/elkies28-rank/checks/K28ActualClassNumber/replay.py
```

Expect 3165 boxes (6 permitting the rational line), 6542 local Euler factors, and the four inequalities above. The two numerical components can also be replayed separately with [unit_box_certificate.py](<unit_box_certificate.py>) and [residue_upper_certificate.py](<residue_upper_certificate.py>). Arithmetic uses no numerical linear algebra library, CAS, random state or network. There is no import of the rank-28 relations. For audited output and timings, see [RESULT.md](<RESULT.md>).

## Identification of the field and maximal order

At base `de48962e4b8bc27e00208b98b5d31e635f6d30c3`, [K28Cubic.lean](<../../../../proof/K28Cubic.lean>) defines `K28Cubic.K = Q(alpha)` with `alpha^3 + A alpha + C = 0` and proves irreducibility. [K28MaximalOrder.lean](<../../../../proof/K28MaximalOrder.lean#L13-L32>) gives `eta = (alpha^2 - K alpha + ETA_D)/INDEX`; [K28MaximalClosure.lean](<../../../../proof/K28MaximalClosure.lean#L133-L198>) gives the actual integral basis `(1, alpha, eta)` and `Dfield_eq_numberField_discr`. Here `INDEX` is the index of the *polynomial order*, not a relation index. Write `D = Dfield`. The replay cross-checks `-4 A^3 - 27 C^2 = INDEX^2 D` and nonsquareness, and brackets all three real roots in disjoint rational intervals. Its inputs are these field constants. [K28AnalyticClassNumber.lean](<../../../../proof/K28AnalyticClassNumber.lean#L28-L62>) specializes the residue formula to `4 R h_K = (Res zeta_K) sqrt(D)`; its [Nat.card bridge](<../../../../proof/K28AnalyticClassNumber.lean#L119-L124>) concerns the ordinary class group. The base mathlib theorem `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT` identifies its algebraic residue expression with the limit from the right.

## Geometric bridge and rounding

Let `steps = n`, `step_bits = w`, `t = nw`, and `S = t+20`. For a unit put `z_i = log_2 |sigma_i(u)|`, so `sum z_i = 0`. If each `z_i` is in `[-t,t]`, start with labels `ceil(z_i/w)` in `[-n,n]`, whose sum is 0, 1 or 2. Increase labels (without exceeding `n`) until their sum is 2; there is room since `3n >= 3`. Thus the unit is in one of the tested boxes `|sigma_i(u)| <= 2^(w*i_i)` with `i_1+i_2+i_3=2` and `-n <= i_j <= n`. The boxes dominate absolute values, so no sign assumption is made. Inclusion-exclusion on triples in `[-n,n]^3` with this sum gives `3n(n+1)-3`.

Let `E` be the 3-by-3 real embedding matrix of the integral basis, with rows indexed by embeddings. The determinant has absolute value `sqrt(D) > 2^228`. Each `|alpha_i| < 2^94`, `|eta_i| < 2^145`; the latter follows from `INDEX > 2^45`, `|K| < 2^92`, `|ETA_D| < 2^184`. Cramer's rule bounds *each* coefficient `a_j` of any integral element in any tested box by `|a_j| < 2^(t+14)`: the largest determinant bound is `6 * 2^t * 2^94 * 2^145`, divided by `sqrt(D)`.

Use the integer row basis `B` formed by scaling embedding coordinate `i` by `2^(S-w*i_i)`, replacing roots by the left endpoints of their exact dyadic intervals, and flooring entries. The intervals have length `2^-(S+t+100)` and each has an exact sign change. The derivative bound `|eta'(r)| < 2^96` holds throughout the initial intervals, so before flooring the error is `< 2^-4` in any scaled coordinate (`2^(S+t)` is the largest scale). Each entry of `B` differs from the corresponding true scaled entry by `< 2`. Consequently the lattice vector with coefficients `a_j` for a box point has each absolute coordinate `< 2^S + 6*2^(t+14) < 2^(S+1)`, and squared Euclidean norm `< M = 12*2^(2S)`.

In every box the verifier checks `b = U B`, `|det U|=1`, then bounds the lengths of the Gram–Schmidt basis using only dot products and determinants. Write `G0=||b0||²`, `G1=det Gram(b0,b1)`, `G2=det(b)²`. If the last nonzero coefficient of a lattice vector in `b` is `j`, its norm squared is at least the `j`-th Gram–Schmidt squared length `G0`, `G1/G0`, or `G2/G1`, respectively. The verifier checks `G1/G0 > M`, `G2/G1 > M`, and either `G0 > M` or that `b0` comes from `±1` in the integral basis. Therefore only rational integers can be box points. LLL supplies a candidate integer `U`; no assertion that LLL predicts the shortest vector is used, and all relevant inequalities are checked.

In the two coordinates of the ordinary logarithmic unit lattice, the centrally symmetric hexagon `|x|,|y|,|x+y| <= t log(2)` has area `3(t log(2))²`. The only rational units are `±1`, which map to zero. By Minkowski's convex body theorem the area is at most `4R`. The first three positive terms in the atanh series for `log(2)` at `1/3` give `log(2) > 69/100`, so the replay's integer lower bound is strict.

## Analytic bridge: a comparison, not a truncated product at 1

Since the irreducible cubic has nonsquare discriminant, its normal closure has group `S_3`. Put `L(s) = zeta_K(s)/zeta(s)`. This is the Artin `L`-function of the degree-two standard character: the cubic permutation representation is the sum of the trivial and standard representations, so the conductor-discriminant formula gives conductor `D` for the standard representation. It is induced from a nontrivial order-three character of the alternating subgroup. Hence `L` is the Hecke `L`-function of a nontrivial finite-order character of the real quadratic resolvent, and its completion is entire of order at most one. The archimedean factor is the ratio of the cubic and rational factors (`K` is totally real); the ratio of Dedekind completions also gives the symmetry:

`Lambda(s) = D^(s/2) pi^(-s) Gamma(s/2)^2 L(s) = Lambda(1-s)`.

For clarity, [Louboutin, *Upper Bounds for Residues of Dedekind Zeta Functions and Class Numbers of Cubic and Quartic Number Fields*](https://www.ams.org/journals/mcom/2011-80-275/S0025-5718-2011-02457-9/S0025-5718-2011-02457-9.pdf) treats unconditional residue bounds for cubics using the entire zeta quotient. Here the field-specific comparison follows directly from the completed function: the Euler product and symmetry place its zeros in `0 <= Re(s) <= 1`. Center at `1/2`; in the order-one Hadamard factorization, pairing noncentral zeros at `a,-a` in the centered variable cancels the elementary exponential factors. The paired product converges locally since `sum |a|^(-2)` converges. Evenness eliminates the remaining linear exponential (the central vanishing order `m` is even). For real `x=s-1/2 > 1/2` the logarithmic derivative consequently has real part

`m/x + sum_pairs Re(1/(x-a) + 1/(x+a)) >= 0`,

because `|Re(a)| <= 1/2`, **not** because `Re(a)=0`. The Euler product gives `Lambda(s) > 0` there; thus monotonicity and continuity at 1 give `Lambda(1) <= Lambda(s)`. At `s=81/80`, log-convexity of Gamma between `1/2` and `1`, and `pi > 1`, imply `pi^(-s) Gamma(s/2)^2 <= 1`. Since `Gamma(1/2)^2=pi`, one obtains

`Res zeta_K = L(1) <= D^(1/160) L(81/80)`.

For a rational prime `p`, let `x = p^(-s)`. The local factor in `zeta_K / zeta^3` is `(1-x)^3 / product_{P|p}(1-x^f(P/p)) <= 1`, so dropping only these ratios beyond 65536 gives an **upper bound**. The script computes splitting types by `deg gcd(X^p-X, X^3+A X+C)` for `p` not dividing the polynomial-order index; ramification is detected by divisibility of `D`. At the seven index-exception primes it instead evaluates the multiplication table of the *maximal* basis against every `F_p` assignment to `alpha,eta`; the ring maps precisely count degree-one primes. Cubic degree and ramification fix the possible residue-degree lists. Every ratio is nonincreasing in `x`; the script exactly rounds `p^(-81/80)` down via an 80th-power comparison, and the cumulative product up. Finally `zeta(81/80) < 81` by integral comparison and `D^(1/160) < 29/4` by exact powers. No assertion about a small Euler-product remainder at `s=1` is made.

## Limits

The original output is the strict one-sided residue/regulator comparison above, and no regulator interval of useful relative accuracy, fundamental unit, or exact `h_K` is inferred. A separately reproduced strict **lower residue endpoint**, `60363/1000000 < residue`, is in `RESIDUE_LOWER.md`; it still leaves a factor of roughly 20,000 across the two residue endpoints, not a narrowly bounded class number. A fixed prime cutoff at `s=1` is not a numerical class-number certificate. A direct smoothed `L`-sum has conductor scale `sqrt(D)/pi` (about `1.76e68`), and induction from the quadratic resolvent does not remove this scale.

For that relative route, let `F` be the quadratic resolvent and `M` the `S_3` closure. The [proved factorization of D](<../../../../proof/K28IndexCandidates.lean#L15-L47>) gives `D = 8` times an odd squarefree integer, so `D_F = D`. Artin factorization gives `zeta_M = zeta_F L^2` and `D_M = D_F D^2`; therefore `M/F` is an everywhere-unramified cyclic cubic extension (there is no real ramification). Its corresponding nontrivial ordinary class character of `F` still has completed conductor `D_F = D` over `Q`. The all-real residue formulas give `h_M R_M = (h_F R_F)(h_K R_K)^2`, which does not remove the unknown regulator. This is not a CM relative class-number problem; rewriting the class relation in algebraic form introduces a unit index, not a finite negative-integer special-value evaluation of `h_K`.

GP/Sage were not installed in the inspected WSL environment. The historical default `bnfinit` at roughly 1 GB and 4 GB did not supply a BNF or units; neither failure was rerun here. PARI [compact `bnfunits`](https://pari.math.u-bordeaux.fr/pub/pari/manuals/2.18.1/users.pdf) only solves representation once unit relations have been found. No GRH-dependent `bnfinit`/`bnfcertify`, full-library Lean rebuild, K28 saturation or rank-28 row checks were run for this certificate. In particular, an independently found unit pair would still need saturation/fully certified regulator and sufficiently tight unconditional residue bounds (or a different exact class-number method).
