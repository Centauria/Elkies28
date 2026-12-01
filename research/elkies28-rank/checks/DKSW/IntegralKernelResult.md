# Coordinator verification: bounded coefficient-level DKSW interface

Accepted from `smx4q9ome/m1` **only in the coefficient-level scope below**.
The coordinator compared the accepted dependency sources byte-for-byte and
freshly rebuilt these four modules serially with Lean 4.33.1. All 15 principal
axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
The independent log is `IntegralKernel.replay.log`. No literal source
annihilation, relation at the actual dyadic layer, unit, or root theorem is
claimed.

The separate layer draft from `smx4q9ome/m2` is **not compiled**: see
`LayerInstantiationBoundary.md`. Its four general `ActionIdentity`
compatibility declarations were separately replayed; that does not verify the
literal layer adapter. A later source check found
`RitterWeissRayAction.rayNorm_eq_range`, which computes `rayNorm` under its
explicit action-compatibility premise as an `id + c` range. This is useful for
the next transport step but supplies neither that transport nor the
splitting-set descent and normalization inputs identified below.

The following is the member's scoped report.

# Direction B: checked integral content of dyadic tensor annihilation

## Outcome

Four Lean 4.33.1 modules compile serially at repository commit
`3ee3c6618953ad020767a6fae51224e5a0eccf0d`. Their principal declarations use only
`propext`, `Classical.choice`, and `Quot.sound`.

The new mathematical result is

```lean
(1 : ℤ_[2]) ⊗ₜ[ℤ] q = 0  →  ∃ m : ℤ, ¬ (2 : ℤ) ∣ m ∧ m • q = 0
```

for **every** additive commutative group, with no finiteness hypothesis. The
converse and hence the exact `↔` characterization are also proved. Thus the
2-adic source statement does contain integral information, but only up to an odd
multiplier. This sharpens the earlier `ZMod 3` counterexample: tensor zero does
not imply `q = 0`; it is equivalent to some odd integral scalar killing `q`.

The complementary checked result is

```lean
(1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ] q = 0  →
  ∃ N : ℕ, ((2 : ℤ) ^ N) • q = 0.
```

Consequently the dyadic and away-from-two tensor relations **jointly imply
`q = 0` integrally**, by coprimality of the two annihilators. No root DKSW
theorem, unit construction, ERH, or Elkies28 result is claimed.

## Files and checked declarations

* `DyadicIntegralKernel.lean`
  * `exists_not_two_dvd_zsmul_eq_zero_of_one_tmul_eq_zero` is the result above.
  * `one_tmul_eq_zero_of_not_two_dvd_zsmul_eq_zero` and
    `one_tmul_eq_zero_iff_exists_not_two_dvd_zsmul_eq_zero` prove the converse
    and exact equivalence.
  * `zsmul_eq_zero_of_not_two_dvd_of_two_pow_zsmul_eq_zero` combines an odd
    annihilator with a `(2^N : ℤ)`-annihilator to prove `q = 0` by Bézout.
* `AwayTwoIntegralKernel.lean`
  * `exists_two_pow_zsmul_eq_zero_of_one_tmul_eq_zero` is the complementary
    away-from-two result.
  * `zsmul_zero_of_dyadic_and_awayTwo_one_tmul_eq_zero` combines the two exact
    tensor hypotheses to prove integral zero directly.
* `DyadicRayClassIntegral.lean`
  * `exists_not_two_dvd_smooth_principal_of_one_tmul_eq_zero` starts with tensor
    vanishing of the unchanged `DKSW.RayClassObject.divisorClass H T d`. It
    returns `m` with `2 ∤ m` and an actual
    `α : Additive (New.BrumerStark.smoothUnits H T)` satisfying
    `New.BrumerStark.divD H T α = m • d`, together with all `T`-congruences and
    the vanishing of `m • d` at `T`.
  * `exists_smooth_principal_of_one_tmul_and_two_pow` removes `m` when the same
    ray class is explicitly killed by `(2^N : ℤ)`. The original `d`, not just a
    formal quotient equation, is then a smooth principal divisor.
  * `exists_smooth_principal_of_dyadic_and_awayTwo_one_tmul_eq_zero` obtains the
    same unscaled conclusion from the two exact scalar-extension hypotheses.
* `DyadicMinusIntegral.lean`
  * `exists_not_two_dvd_minus_annihilation_of_one_tmul_eq_zero` converts the
    exact accepted two-stage `MinusClass` tensor statement into integral `(9)`
    for `((m : R) * δ)`, retaining the full ring `R` and full module action.
  * `exists_not_two_dvd_principal_correction_of_one_tmul_eq_zero` returns the
    exact full-ring relation
    `((m : R) * δ) • x = z + (1+c) • a` with `z ∈ P`.
  * `minus_annihilation_of_one_tmul_and_two_pow` and
    `exists_principal_correction_of_one_tmul_and_two_pow` prove the unscaled
    literal `(9)` and `(10)` respectively, given the additional explicit
    `(2^N : ℤ)`-relation on the same minus class.
  * `minus_annihilation_of_dyadic_and_awayTwo_one_tmul_eq_zero` and
    `exists_principal_correction_of_dyadic_and_awayTwo_one_tmul_eq_zero`
    give those unscaled conclusions directly from the two tensor hypotheses.

These are coefficient-level statements, not claims that tensor-denominator
vanishing is itself integral annihilation.

## Proof of the localization lemma

Commute `1 ⊗ q` to `q ⊗ 1`. Since `ℤ₂` is a torsion-free module over the
Dedekind domain `ℤ`, it is flat. Apply
`TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective` to
the one-term families `q` and `1`. Injectivity of the required restriction is
`Module.Flat.rTensor_preserves_injective_linearMap` applied to the subtype of
the cyclic span.

The equational criterion gives a finite family `a j : ℤ`, elements `y j : ℤ₂`,
and equalities

```text
1 = Σ j, a j • y j,       a j • q = 0  for every j.
```

If every `a j` were even, the first equation would make `2` divide `1` in `ℤ₂`.
Applying `PadicInt.toZMod` gives `1 = 0` in `ZMod 2`, a contradiction. Hence
some `a j` is not divisible by `2`; choose `m = a j`. The second displayed
family of equations is then exactly `m • q = 0`.

Conversely, `2 ∤ m` gives `IsCoprime m 2`, hence `(m : ℤ₂)` has norm one and is
a unit. Unit scalar multiplication therefore reflects zero and proves the
tensor statement from `m • q = 0`.

The same equational-criterion data over `A = Localization.Away (2 : ℤ)` gives
`1 = Σ a j • y j` and `a j • q = 0`. The implementation obtains flatness through
characteristic zero (hence torsion-freeness) of `A`, avoiding a mismatch between
the localization-algebra and canonical additive-group `Module ℤ` instances.
Choose a common power `2^N` clearing all finitely many denominators of the
`y j`. There are integers `b j` with `y j * 2^N = algebraMap ℤ A (b j)`.
Multiplication of the first equation by this common denominator and
injectivity of `algebraMap ℤ A` yield

```text
2^N = Σ j, a j * b j.
```

Every summand on the right kills `q`, proving the power-of-two relation.

For the coprimality consequence, irreducibility of `2 : ℤ` and `2 ∤ m` give
`IsCoprime m (2^N)`. If the Bézout equation is `a*m + b*2^N = 1`, applying its
integer scalar action to `q` and using both annihilation equations proves
`q = 0`.

## Exact source audit and remaining independent gaps

Primary source retained at `.ultramath/smx4g9qm5/m4/sources/dksw.txt`.
Theorem 2.4 (lines 380–391) uses `Θ_{S,T}/2^(n-1)` in integral `(9)`;
lines 449–459 retain the full correction in `(10)` and the separate
`Θ_{S,T}/2^(n-2)` normalization in `(11)`. The case `n = 1` is separately
classical Stickelberger. None of those cases is proved here.

The current New source gives the following, no more:

1. `dyadic_idelic_annihilation` in
   `New/Congruences/BrumerStark/DyadicIdelicAnnihilation.lean`, lines 65–84,
   concludes `1 ⊗ [θx] = 0` in a `ℤ₂`-tensor of an idelic **minus quotient**.
   Applying the first new lemma yields a genuine odd integral relation on that
   same quotient. It does not by itself remove the odd multiplier.
2. `localizedAnnihilation_of_idelic` in
   `New/Congruences/FirstOrder/DyadicLayerAnnihilation.lean`, lines 224–254,
   targets `LocalizedAnnihilationStatement`, a character/dual statement. It is
   not raw ideal-mul annihilation or accepted `h9`.
3. `New.ideleRayClassGroupEquivIdeal` in
   `Lib/ClassField/Global/RayClassGroup.lean`, lines 760–768, is an additive
   equivalence of the **unquotiented** idelic and ideal ray groups. It does not
   by itself identify `rayNorm` with the accepted `(1+c)` correction quotient,
   nor does it transport the `ℤ[G]`-action.
4. The literal layer in `RitterWeissLayerCharacters.lean` and
   `RitterWeissLayer.lean` uses `S₂ = New.placesDividing H 2` and
   `T = layerPlacesAbove 2 E b q`. Its ideal target is therefore
   `New.IdealRayClassGroup H S₂ T`. The accepted `DKRayClass` and the ray-class
   theorem compiled here use the unlocalized `New.BrumerStark` divisor quotient
   with splitting set `∅`. A genuine `S₂`-to-unlocalized descent is still
   required. The compiled theorem has **not** been presented as an instantiation
   of the dyadic source on the wrong class group.
5. `inverseClassTheta` and `word(θ)` in `RitterWeissLayerCharacters.lean` and
   `RitterWeissLayerFitting.lean` have coefficients `θ : labels → ℤ` but no
   displayed `2^(n-1)` scaling field. `RitterWeissLayerFitting.lean` assumes
   Fitting membership (`hfit`) or a determinant divisibility plus surjectivity;
   it does not prove the Ritter–Weiss main theorem. A separate identity is
   needed between the actual normalized DKSW `δ = Θ/2^(n-1)` and the source
   word used in the Fitting hypothesis. Lexeme equality is not such a proof.
6. `DK13LayerStatement` in `New/LiteratureInputs/DasguptaKakdeLiteral.lean` is
   away-from-two Fitting membership on the full Pontryagin dual over the group
   ring. It is not definitionally the `ℤ`-tensor premise consumed here. The
   remaining away-from-two lemma must supply, on the same transported minus
   class `q`, the precise statement
   `(1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ] q = 0` (or equivalently its checked
   power-of-two consequence), and must join it to the source dual/Fitting
   formulation without changing tensor rings.

Accordingly the still-open independent work is: prove the source Fitting input;
construct and normalize the actual `δ`; identify or descend the correct class
module and its full `ℤ[G]`-action on the `(1+c)` quotient; and derive the exact
away-from-two tensor relation from the source. After those are supplied, the
checked lemmas here perform the odd/2-power coefficient assembly and produce
literal `(9)/(10)` without rationalizing the class module.

## Reproduction and trust boundary

Run `./build.sh` from this directory. It builds the four modules serially,
prints all axiom reports, checks for forbidden proof tokens, and records version
and hashes. `Build.replay.log` is the complete output of the final replay.

The script uses the previously accepted, read-only dependency oleans in
`.ultramath/smx4k3onp/m2/build` and `.ultramath/smx4mikcp/m2/build`.
`RayClassObjectInterface.lean` in the former is byte-identical to the retained
current source (SHA-256
`1507d6d2e46981ca8e89379e554c541308605beff2c4755a3547e763b88dee46`).
No whole Axiom/New-tree build, new toolchain, branch, push, publication, or git
commit was made. The 79-file/43k-line import closure of `RayClassGroup` and the
much larger Ritter–Weiss closure were deliberately not launched.
