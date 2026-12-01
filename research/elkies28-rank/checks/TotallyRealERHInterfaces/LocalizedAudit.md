# Scoped BDF/KSW application audit (direction D)

## Result

The proposed conditional chain is viable, with one object correction: **15 is not the ordinary K28 class-group 2-rank**. BDF generation and the original KSW matrix give the ordinary bound `g <= 20`; `15` is the bound for the small-localized quotient `Cl(O_{K,S0})[2]` after removing 17 columns. The final `15 -> 13` step is valid only because further localization is a surjection on square-class spaces whose kernel is **exactly** the large-ramified span `W`, together with `dim W = 2`.

I checked the exact algebra in Lean 4.33.1. The literal consumer `Elkies28.ERHAudit.classTorsionRank2_le_thirteen_of_localization_certificate` concludes `SelmerUnitClass.classTorsionRank2 B <= 13` for genuine Dedekind domains `A,B`. It requires a surjective class-group homomorphism, exactness `ker(e mod 2) = W`, `finrank W = 2`, and the independent bound `classTorsionRank2 A <= 15`. This is an exact application interface, not a claimed proof of the numerical K28 inputs or final Elkies rank.

## 1. Pinned ERH interface and scope

The local Axiom source commit is `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`, confirmed by `git -C ../../../.scratch/literature/erh-totally-real rev-parse HEAD`. Its `lean-toolchain` says `leanprover/lean4:v4.36.0`; no upstream build was attempted.

Actual declarations read in `main.lean`:

* `totallyReal_normTwist` (lines 35--40): for totally real `k` and `1/2 < rho.re`, nonvanishing of `entireRayHeckeL k (normRayClassChar k chi) rho`.
* `totallyReal_poleRemovedZeta` (lines 43--47): the same conclusion for the norm character of the trivial modulus-one Dirichlet character.

These are one-sided entire-Ray-Hecke-L statements, not themselves completed-Dedekind-zeta critical-strip GRH. The required trivial-character identification and functional-equation reflection belong to direction A and are not reproved here. `external.lean` actually declares `External.averagedColmez`, `External.dkswDyadicUnits`, and `External.dasguptaKakde`; the source is not standard-axiom-only. This blocks direct use in the no-extra-axiom final Lean objective, but the published mathematical inputs are separate, potentially dischargable work. That axiom fact is not the finding of this audit.

No Bach/BDF generation declaration was found in the pinned upstream source. A final Lean chain must therefore supply BDF separately; ERH declarations alone are not the finite generation theorem.

## 2. Exact BDF criterion and quadratic specialization

Primary source read: Belabas--Diaz y Diaz--Friedman, *Small generators of the ideal class group*, author PDF previously saved as `../../../.ultramath/smx3a2pac/m8/sources/OnBach.pdf`, SHA-256 `e619d0f0c52bfddd0316e354d72c1b3b7946d85a1cdcbad05aac990cf911fc78`; text is `OnBach.txt` beside it.

* **Theorem 2.1, p.5, equations (5)--(8):** if small primes do not generate, choose a nontrivial class character `kappa` trivial on them. The proof uses RH for this `kappa` to write its zeros as `1/2 + i gamma` and discard its nonnegative Fourier-transform sum. The trivial-character zero sum is then substituted using the exact Weil formula; RH for `chi_0` is not used there.
* **Quadratic restriction:** take `H = <C^2, [p] : Np < T>`. If `H != C`, then `C/H` has exponent two, so a nonzero character of `C/H` yields a quadratic `kappa`. Replaying Theorem 2.1 therefore needs RH only for quadratic unramified class characters, not all ideal-class characters.
* **Corollary 2.2, p.6, equation (10), and equation (13), p.7:** the precise sufficient inequality is

  `2 Sigma > log Delta - n(gamma + log(8pi) - c1/log T) - r1(pi/2 - c2/log T)`.

  Equation (13) estimates the archimedean integral by `(n c1 + r1 c2)/log T`. With the definitions on the next page this is exactly

  `D = log Delta - n(gamma + log(8pi)) - r1*pi/2`,
  `S(T) = 2 Sigma - (n c1 + r1 c2)/log T`, and `S(T) > D` (equation (14)).

  Moving the negative constant term of `S(T)` to the right gives the **plus** constant required by Theorem 2.1. There is no sign error in the existing `S(200440) > D` application.
* **Strict cutoff:** Theorem 2.1 and Corollary 2.2 generate by prime ideals of norm strictly `< T`. Thus `T = 200440` means all integral norms `<= 200439`, matching KSW's printed Belabas bound `200,439`. The final words of the Theorem 2.1 proof saying “not exceeding T” do not weaken the displayed strict `<T` statement.

For a quadratic class character, class field theory gives an everywhere unramified quadratic `L/K` with `L(s,kappa) = zeta_L(s)/zeta_K(s)`. Dedekind GRH for `K,L` therefore supplies the needed character RH (using holomorphy of the nontrivial Hecke L-function and the factorization). In the Milne all-place convention, such an `L` over totally real K28 is totally real. The analytic ERH-to-GRH transport remains a separate premise, as noted above.

## 3. The 200440 finite certificate and degree handling

I compared the existing directed-interval implementation `../../../.ultramath/smx3a2pac/m8/checks/verify_belabas_interval.py` line by line with equation (14). For every prime ideal it sets `N = Norm(p)` and sums `2 log(N)(1-log(N^m)/log T)/sqrt(N^m)` exactly while `N^m < T`; it then subtracts the displayed `(3c1+3c2)/log T` and `D`. Its retained receipt has 18,300 prime-power terms and rigorous lower endpoint

`S(200440)-D > 0.104353778850027313133120224163... > 0`.

I did not rerun this finite computation or the KSW matrix/rank jobs. Thus positivity is a checked source-and-receipt match, not a newly regenerated computational certificate.

Restriction to degree-one primes in a cubic field is valid, including at ramified primes. For rational `p`, `sum_{P|p} e_P f_P = 3`.

* `f_P = 3` forces `e_P = 1` and `P = (p)`, so its class is trivial.
* `f_P = 2` forces the remaining term to have `e = f = 1`, and both ramification exponents are one. Thus `(p) = P P'`, with `P'` degree one; additively `[P]+[P']=0`, so `[P]` is redundant modulo squares. Moreover `NP < T` implies `NP' = p < T`, so the partner is in the same BDF factor base.

This justifies KSW section 4.2, pp.6--7 (lines 309--314 of my `ksw-elkies.txt`).

## 4. Matrix bounds and the object correction

KSW section 4.1 (p.6) says nullity bounds only the subspace generated by the factor base. With BDF generation, principal-ideal rows lie in the kernel of the resulting surjection onto `C/2C`, so row rank bounds the full class quotient; relation completeness is unnecessary.

The numerical objects must not be conflated:

1. The original retained matrix has 92,638 columns, rank 92,618 and nullity 20. BDF generation plus verified principal relations therefore gives **ordinary** `g <= 20`, not 15. The 307 deleted empty columns have norms at least 504817, outside the strict BDF factor base.
2. Removing the 17 degree-one small-bad columns gives a 149155-by-92621 matrix of rank 92606 and nullity 15. Localization kills those 17 classes; at 7,11,13, principality of `(p)=P_1P_2` also kills the residue-degree-two partner modulo squares. Hence intended `15` is `g_{S0} <= 15`, not an ordinary-class-rank assertion.
3. Calling “global class mod-2 dimension 15” the ordinary class group would be a concrete mismatch: KSW's own computation has ordinary nullity 20, and the existing lower-bound chain requires ordinary `g >= 20`.

These numerical facts and their conditional interpretation are in `research/elkies28-rank/checks/LocalizedClass/README.md`, especially lines 25--44 and 64--89. They were not recomputed here.

## 5. Why `dim W = 2` needs exact localization

Let `C0 = Cl(O_{K,S0})`, `CS = Cl(O_{K,S})`, with canonical extension `e : C0 -> CS`. Extension is surjective. Its kernel is generated by classes of primes in `S \ S0`: if an ideal becomes principal after extension, compare valuations away from `S` with those of the principal generator. Passing to square-class quotients preserves surjectivity and does not enlarge the kernel image: if `e(x)=2y`, choose `z` with `e(z)=y`; then `x-2z in ker(e)`.

For each large rational prime, `(p_i)=r_i^2 u_i`, so `[u_i]=-2[r_i]=0` in `C0/2C0`. The induced kernel is exactly `W = span_F2{[r_1],[r_2],[r_3]}`, and `CS/2CS = (C0/2C0)/W`.

The derivative relation gives `dim W <= 2`; the two externally computed class characters with evaluations 110 and 101 give `dim W >= 2` (`checks/ClassCharacterDimTwo/Claim.md`, lines 105--127). So `dim W = 2`. Exactness, not the dimension formula alone, yields

`g_S = g_{S0} - dim W <= 15 - 2 = 13`.

The checked wrapper implements precisely this argument. Instantiating it for the genuine `T.integer` target still requires:

* transport actual small/full bad-place sets and rings to `A,B` and canonical extension to `e`;
* prove the induced square-class kernel is exactly the externally computed `W` (surjectivity alone is insufficient);
* import the `dim W = 2` number-field certificate and conditional `g_{S0} <= 15` generation/relation/rank certificate;
* supply quadratic Dedekind GRH from the actual ERH statements and reflection, and formalize or otherwise certify BDF;
* eliminate the three external ERH literature axioms for any final standard-axiom-only Lean proof.

## 6. Files and verification performed here

* `ERHGenerationApplication.lean`: quotient/surjection lemmas; `finrank_le_thirteen_of_surjective_of_ker_eq` is the main exactness form.
* `LocalizedThirteenInterface.lean`: induced square-class map and literal `classTorsionRank2 ... <= 13` wrapper.
* `ERHGenerationApplication.build.log`, `LocalizedThirteenInterface.build.log`: successful builds and axiom reports.
* `Consumer.lean`, `Consumer.log`: independently imports the wrapper, prints its full type, and confirms axioms exactly `[propext, Classical.choice, Quot.sound]`.

Commands (in this directory):

```sh
lean -o ERHGenerationApplication.olean ERHGenerationApplication.lean
export LEAN_PATH=".:../../../.scratch/descent-export:../../../research/elkies28-rank/checks:$LEAN_PATH"
lean -o LocalizedThirteenInterface.olean LocalizedThirteenInterface.lean
lean Consumer.lean
```

All exited 0. A declaration scan found no `sorry`, `admit`, new `axiom`, `opaque`, or `native_decide` in these three new source files. No huge build, class-group search, PARI `bnfinit`, Minkowski enumeration, modular-symbol calculation, or KSW matrix recomputation was run.

## 7. Repository-root rebuild after path review

The files persist under `.ultramath/smx4g9qm5/m1/`. I also rebuilt from the repository root with:

```sh
lean -o .ultramath/smx4g9qm5/m1/ERHGenerationApplication.olean \
  .ultramath/smx4g9qm5/m1/ERHGenerationApplication.lean
export LEAN_PATH=".ultramath/smx4g9qm5/m1:.scratch/descent-export:research/elkies28-rank/checks:$LEAN_PATH"
lean -o .ultramath/smx4g9qm5/m1/LocalizedThirteenInterface.olean \
  .ultramath/smx4g9qm5/m1/LocalizedThirteenInterface.lean
lean .ultramath/smx4g9qm5/m1/Consumer.lean
```

All three commands exited 0. The receipts are `ERHGenerationApplication.root-build.log`, `LocalizedThirteenInterface.root-build.log`, and `Consumer.root-build.log` in the same directory. The independent root consumer again reports exactly `[propext, Classical.choice, Quot.sound]` for the literal `classTorsionRank2 ... <= 13` theorem.
