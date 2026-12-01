# DKSW (11): principal ideal to actual finite-place valuations

## Scope

This is direction C/d2, a bounded consumer of an **explicitly assumed** equation
(11), not a proof of DKSW annihilation, of (10), or of the existence of `u`.
No public note, branch, commit, ERH result, or rank result is involved.

The retained source
`.ultramath/smx4g9qm5/m4/sources/dksw.txt`, DKSW arXiv:2310.16399v1 p. 9,
writes

```
P^(Theta_(S,T)/2^(n-2)) = (u)                                            (11)
```

after applying `1-c` to (10). The interface here allows arbitrary integer
coefficients, including negative ones, on a finitely supported prime divisor.

## Checked result

`DKSW.PrincipalDivisor.neg_log_valuation_eq_of_principal_eq` takes a Dedekind
domain `R` with fraction field `K`, a nonzero `u : K`, and
`d : HeightOneSpectrum R →₀ ℤ`. Its explicitly named premise `h11` is the
actual equality of fractional ideals

```
FractionalIdeal.spanSingleton R⁰ u =
  d.prod (fun v n => (v.asIdeal : FractionalIdeal R⁰ K) ^ n).
```

For every height-one prime `v`, it concludes

```
-(v.valuation K u).log = d v.
```

This is the normalized additive order used in the literal
`DKSWDyadicUnits` character sum. Companion theorems conclude
`v.valuation K u = WithZero.exp (-(d v))` and, for `v ∉ d.support`, the actual
multiplicative valuation equality `v.valuation K u = 1`. Thus the literal
away-from-`p` clause is **order zero**, not a principal-ideal exponent one.

The proof does not merely identify abstract coefficient vectors.
`valuation_inv_eq_exp_count` first compares the principal generator with the
fractional-ideal count, by writing `u=a/b`, applying `count_well_defined`,
`valuation_of_algebraMap`, and `intValuation_if_neg`. Mathlib's
`FractionalIdeal.count_finsuppProd` then reads the coefficients of the other
side of `h11`.

For the regular two-place shape, `twoPrimeDivisor P Q a b` is
`single P a + single Q b`. If `P ≠ Q`, its coefficients at `P` and `Q` are `a`
and `b`; outside both places it is zero. The theorem
`neg_log_at_first_of_principal_eq_twoPrime` is an on-support control, while
`valuation_eq_one_off_twoPrimes` gives the off-orbit conclusion. No action or
Fourier argument is introduced here; one may later take `Q=c • P` in the source
application.

## Concrete independent controls

`DKSWPrincipalDivisorControls.lean` constructs genuine height-one primes
`P2=(2)` and `P3=(3)` of `ℤ`. It proves the actual fractional-ideal equality
`span_two_eq_prime` for `(2 : ℚ)` and then checks:

* `order_at_P2`: `-(P2.valuation ℚ 2).log = 1` (on support);
* `valuation_at_P3`: `P3.valuation ℚ 2 = 1` (off support).

These examples do not invoke any DKSW statement and their axiom reports contain
no `sorryAx`.

## Existing objects inspected and transport status

The current literal `New.FinPlace H` is definitionally
`HeightOneSpectrum (𝓞 H)` in `Lib/Adelic/Adeles/Basic.lean`, so these theorems
apply without a copy of the place object. Relevant existing implementations are:

* `New.BrumerStark.ordAt` in `New/Congruences/BrumerStark/SelmerModule.lean`;
* `divMap`, `divisorsOff`, and the one-place integral special case
  `ordAt_of_pow_eq_span` in `RayClassDivisors.lean`;
* `principalDivisorOff` and `IdealRayClassGroup` in
  `Lib/ClassField/Global/RayClassGroup.lean`;
* `divOffS` in `Lib/ClassField/Global/QuadraticHeckeFamily.lean`.

A repository-wide exact search found no declaration named `finRayClass` in the
current `.lean` tree, so none was fabricated. The present result avoids that
naming issue and uses the actual fractional-ideal and FinPlace APIs.
`Lib/ClassField/Places/Ideles.lean` contains a private quotient-form generator
calculation similar to the first lemma, but not an exported general
(11)-to-coefficient theorem; the proof here is independently compiled from
Mathlib.

What remains attached to the genuine arithmetic application is precise:

1. produce `u : Hˣ` and the source equation `h11` from integral Z[G]-actions
   and ray-class witnesses;
2. identify its `d` with the coefficients of `Theta_(S,T)/2^(n-2)` and prove
   `d` is supported only on the explicitly selected split orbit above `p`;
3. transport those coefficients to `layerEulerReading` and retain separately
   the T-coprime and congruence conditions.

This file proves none of those three arithmetic steps. In particular it does
not infer off-orbit vanishing from a norm-one assertion, and it does not claim
that `p9_main_integral` or a minus quotient acts directly on fractional ideals.

## Replay and audit

From `.ultramath/smx4k3onp/m4/` with the configured Lean 4.33.1 environment:

```sh
lean -o DKSWPrincipalDivisor.olean DKSWPrincipalDivisor.lean
export LEAN_PATH="$PWD:$LEAN_PATH"
lean DKSWPrincipalDivisorControls.lean
```

Logs: `Build.log` and `ControlsBuild.log`. Every principal `#print axioms`
report is contained in `{propext, Classical.choice, Quot.sound}`. There is no
`sorry`, `admit`, new `axiom`, `opaque`, `native_decide`, or `unsafe` proof in
the two source files.
