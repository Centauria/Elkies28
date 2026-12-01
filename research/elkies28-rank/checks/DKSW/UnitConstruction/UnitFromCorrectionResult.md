# DKSW direction F: actual unit from (9)/(10)

## Outcome

Three new Lean 4.36 modules construct the DKSW unit on the **actual transported
module of nonzero fractional ideals away from the literal smoothing set**.
They do not assume a unit, equation (11), a Fitting membership, an Euler-reading
identity, or the statement of `DKSWDyadicUnits`.

The central construction takes a genuine ideal-level equation (10)
```
δ • x = principalIdealOff H T z + (1 + of c) • a
```
with `z : New.BrumerStark.smoothUnits H T`, sets `u = z / smoothAct T c z`, and
proves
```
principalIdealOff H T u = ((1 - of c) * δ) • x.
```
This is the actual principal fractional ideal, not an abstract coefficient
vector. The proof first identifies the transported action on principal ideals
with `smoothAct`, then applies the retained integral `(10) => (11)` theorem.
The same ideal equation yields every normalized finite-place reading directly:
```
-(w.valuation H u).log = idealDivisorOff H T (((1 - of c) * δ) • x) w.
```
Complex conjugation compatibility gives the norm-one conclusion at every
complex embedding; subtype membership in `smoothUnits` gives every `T`
congruence.

## Checked declarations

### `UnitFromPrincipalCorrection.lean`

* `principalIdealOff_smoothAct`
* `principalIdealOff_div_smoothAct`
* `exists_smoothUnit_of_principalCorrection`
* `valuation_eq_one_of_principalCorrection_of_divisor_eq_zero`
* `layer_exists_smoothUnit_of_principalCorrection`

The last theorem specializes to `RibetLayerGroup 2 E b`, actual
`layerConjugation`, and `layerPlacesAbove`. Involutivity is `layerConj_sq`;
all-embedding compatibility is the already compiled source theorem
`twistAutLayerField_star_complexEmbedding`; smoothing stability is the checked
`stablePrimes_layerPlacesAbove`.

### `UnitDivisorSupport.lean`

* `sum_character_mul_neg_log_valuation_eq_idealDivisor`
* `idealDivisorOff_of_smul_eq_zero`
* `idealDivisorOff_group_smul_eq_zero`
* `idealDivisorOff_group_smul_eq_zero_of_below_ne`
* `below_primeAct_algEquiv`
* `mem_layerPlacesAbove_iff_below`
* `layer_unit_valuation_sub_one_lt_one_of_below_eq`
* `layer_idealDivisorOff_group_smul_eq_zero_of_below_ne`
* `layer_unit_valuation_eq_one_of_below_ne`

The support theorem is an induction on the actual integral group algebra. It
uses `divAct_apply` at `primeAct g⁻¹ w`; the base calculation is the checked
`under_primeAct_algEquiv`. Thus, if the original ideal is supported above `p`,
the constructed unit has the literal off-`p` valuation conclusion. The first
theorem converts the pointwise readings to arbitrary finite character sums,
including the inverse-orbit indexing upon instantiation. The two additional
theorems identify nested `layerPlacesAbove` membership with the literal direct
`below` premise and return the endpoint-form `T`-congruence.

### `UnitFromMinusAnnihilation.lean`

* `exists_smoothUnit_of_group_minusAnnihilation`
* `layer_exists_smoothUnit_of_group_minusAnnihilation`

These consume (9) on the actual two-stage quotient
`MinusClass cR (principalSubmoduleOfGroupAction T)`. They return the original
smooth `z`, correction `a`, equation (10), and the constructed unit with all
conclusions above. No replacement module or unlocalized class-group stand-in
is introduced.

All 16 `#print axioms` rows contain only `propext`, `Classical.choice`, and
`Quot.sound`. There is no `sorry`, `admit`, new `axiom`, `native_decide`,
`opaque`, or `unsafe` declaration.

## Exact remaining nonlocal arrows

These modules close the local unit construction after the source class-group
input. They deliberately do **not** claim the following:

1. construction or transport of a true normalized `δ` and its annihilation (9),
   including dyadic plus away-from-two integrality;
2. identification of the divisor coefficients on the complete-split orbit with
   DKSW's normalized Stickelberger element and `layerEulerReading`;
3. the separate classical `n=1, F=ℚ` case.

Thus the remaining analytic character clause is reduced precisely to an
identity for `idealDivisorOff (((1-c)δ) • x)` on the inverse orbit. It is not
silently assumed by any theorem here.

## Verification

From this directory, `./replay.sh` serializes on the project compile lock,
uses explicit `elan run leanprover/lean4:v4.36.0`, obtains `LEAN_PATH` from the
retained Lake environment, rebuilds the three modules with the project options,
checks all 16 axiom rows, scans for forbidden constructs, and writes hashes to
`result-sources.sha256`.
