# DKSW direction C: local-unit and character-reading interfaces

## Compiled outcome

`checks/DKSWLocalUnitReadings.lean` proves six small API lemmas with no `sorry`,
new axiom, `opaque`, `native_decide`, or `unsafe` declaration.

1. `norm_div_eq_one_of_map_star`: for any field `H`, ring automorphism `c`,
   embedding `φ : H →+* ℂ`, compatibility `φ (c z) = star (φ z)`, and nonzero
   `z / c z`, proves `‖φ (z / c z)‖ = 1`. It needs neither a CM instance nor
   an involutivity assumption.
2. `norm_coe_eq_one_of_coe_div`: the same statement for actual `z u : Hˣ` and
   `(u : H) = z / c z`; nonvanishing comes from `u.ne_zero`.
3. `forall_norm_coe_eq_one_of_coe_div`: the literal `∀ φ : H →+* ℂ` conclusion,
   with compatibility required for every `φ`.
4. `ordAt_eq_neg_log_valuation`: unfolds the actual
   `New.BrumerStark.ordAt` from `New/Congruences/BrumerStark/SelmerModule.lean`
   and identifies it with `-(w.valuation H (x : H)).log`. The proof uses
   `HeightOneSpectrum.valuationOfNeZero_eq` and the `WithZero.exp/log` inverse
   identities; it does not introduce a second valuation convention.
5. `ordAt_eq_of_principal_eq`: from the accepted R6 hypothesis
   ```lean
   FractionalIdeal.spanSingleton (𝓞 H)⁰ (u : H) =
     d.prod (fun v n => (v.asIdeal : FractionalIdeal (𝓞 H)⁰ H) ^ n)
   ```
   proves `New.BrumerStark.ordAt H w (Additive.ofMul u) = d w`. This uses R6's
   genuine `FractionalIdeal.count` argument, not an assumed equality of abstract
   coefficient vectors.
6. `sum_character_mul_neg_log_valuation_eq_sum_divisor`: transports each summand
   `χ g * (-((v g).valuation H (u : H)).log : ℤ)` to `χ g * d (v g)`. The finite
   index type and functions are general, so the inverse-Frobenius labels can be
   inserted directly. No analytic equality is built into this lemma.

All six `#print axioms` outputs contain only `propext`, `Classical.choice`, and
`Quot.sound`; see `checks/DKSWLocalUnitReadings.replay.log`.

## Exact remaining reading conditions

These theorems do not construct `u`, the principal factorization, or its source
annihilation. To turn the last conclusion into the literal
`layerEulerReading` equality, instantiate
```lean
v g := (layerQuotientRestriction 2 E b g⁻¹) • P
χ g := (χ g : ℂ)
```
and supply the still-unproved divisor/theta reading
```lean
∑ g : Q, (χ g : ℂ) * (d (v g) : ℂ) =
  ∑ g : Q, (χ g : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ).
```
A pointwise identity `d (v g) = θ (layerPlusEmb 2 E b g)` suffices but is not
asserted here. One can instead prove the displayed character equality directly.
After that interface, the existing
`ERH.LiteratureInputs.dyadic_theta_all_complex_readings` gives
`layerEulerReading` under its explicit `hη, S, hS, hq₁, hq₂, hz, hθ` premises;
Fourier inversion is already in `DyadicUnitCoefficients` and is not redone.

At the trivial character, the required dyadic depleted zero is already proved
inside `dyadic_theta_all_qz_readings`: a place above `2` belongs to `S`, `hS`
and `hη` make its Euler factor `1 - 1 = 0`. This is an analytic-depletion fact,
not a consequence of the p9 ring calculation or of the lemmas here.

The source proof on p.9 applies its exponent calculation for `n ≥ 2`. Its
`n = 1` case (`F = ℚ`) cites the classical Stickelberger theorem. That base case
is entirely residual here; neither p9 nor this compiled interface handles it.

## Rebuild

From the repository root, serially with Lean 4.33.1:
```bash
export LEAN_PATH="$PWD/.ultramath/smx4mikcp/m3/build:$LEAN_PATH"
lean -o .ultramath/smx4mikcp/m3/build/New/Congruences/BrumerStark/SelmerModule.olean \
  .scratch/literature/erh-totally-real/lean/New/Congruences/BrumerStark/SelmerModule.lean
lean -o .ultramath/smx4mikcp/m3/build/DKSWPrincipalDivisor.olean \
  research/elkies28-rank/checks/DKSW/DKSWPrincipalDivisor.lean
lean -o .ultramath/smx4mikcp/m3/build/DKSWLocalUnitReadings.olean \
  .ultramath/smx4mikcp/m3/checks/DKSWLocalUnitReadings.lean
```
The new file uses the accepted R6 module as a dependency but does not modify
R4/R5/R6, either accepted checkpoint, or any source definition. It proves no
DKSW theorem, annihilation relation, general Euler/L-value reading, or n=1 case.
