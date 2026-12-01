# DKSW direction C: exact tensor/integral gap and source annihilation audit

## Outcome

Five declarations in `DyadicTensorLoss.lean` compile with Lean 4.33.1 and use only
`propext`, `Classical.choice`, and `Quot.sound`.  They give a concrete quotient-form
counterexample to reflecting zero from `Z₂ ⊗[Z] (-)` back to the integral module.
Thus the displayed New-tree Fitting annihilation conclusion is **not by itself** the
integral `h9` consumed by `DKSW.IdealDivisorBridge`.  No source theorem, DKSW
annihilation, unit existence, Euler reading, ERH, or Elkies28 rank result is claimed.

## Exact source positions and normalization

Primary text: `.ultramath/smx4g9qm5/m4/sources/dksw.txt`.

* Lines 380--391 state Theorem 2.4: (8) uses `Θ#_{S,T}/2^(n-1)` on the Pontryagin
  dual and the equivalent (9) uses `Θ_{S,T}/2^(n-1)` on `Cl^T(H)^-`.
* Lines 394--400 separately invoke Strong Brumer--Stark over `Z[1/2]`; lines
  401--444 treat the `Z₂` part using the generalized Ritter--Weiss calculation.
* Lines 449--459 pass from integral (9) to (10) with exponent
  `Θ/2^(n-1)`, then apply `1-c` and use `(1-c)Θ = 2Θ` to obtain (11) with
  `Θ/2^(n-2)`.  These two normalizations must not be identified in the full ring.

The closest generic declaration located in New is
`New.OddPart.RitterWeiss.Tate.minus_tmul_eq_zero_of_mem_fitt`
(`New/Congruences/FirstOrder/RitterWeissMinusCoefficients.lean`, lines 140--148).
Its premise is genuinely a Fitting-membership premise for the image of an integral
`θ : ℤ[D]`, with `Module.Finite`; its conclusion is
```
(1 : O) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • n) : N ⧸ normImage c N) = 0.
```
`New.OddPart.RitterWeiss.Tate.dyadic_idelic_annihilation`
(`New/Congruences/BrumerStark/DyadicIdelicAnnihilation.lean`, lines 65--84)
similarly concludes `1 ⊗ [θx] = 0` for an idèlic minus quotient.  Neither theorem
constructs a scaled DKSW lift `δ`, identifies the module with the accepted
fractional-ideal quotient, or concludes integral quotient vanishing.

The named `LocalizedAnnihilationStatement`
(`New/Congruences/FirstOrder/OddClasses.lean`, lines 3154--3171) is explicitly
on `layerCharsMinus`, the Pontryagin dual of a localized class group.  Its integer
coefficient function satisfies the smoothing equation; there is no displayed
`/2^(n-1)` field in that statement.  The source comment itself calls it strictly
weaker than `BrumerStarkStatement`, and `localizedAnnihilation_of_brumerStark` is a
post-Brumer--Stark adapter, not a route to (9).

## Checked mathematical obstruction

Let `q = 2 • 1` in `ZMod 3` and let `[q]` be its image in `ZMod 3 ⧸ ⊥`.
The file proves
```
q ≠ 0,       [q] ≠ 0,
(1 : ℤ_[2]) ⊗ₜ[ℤ] q = 0,
(1 : ℤ_[2]) ⊗ₜ[ℤ] [q] = 0.
```
The tensor zero follows because `3` is a unit in `ℤ_[2]`, whereas `3 • q = 0`.
The quotient element remains nonzero.  Hence even after an otherwise correct
module identification, the implication
```
1 ⊗ₜ[ℤ] q = 0  ⇒  q = 0
```
is false as a general integral/2-adic interface.  This is not a counterexample to
DKSW Theorem 2.4: the paper supplies the away-from-2 argument separately.  It is a
counterexample to silently using only the displayed New `Z₂`-tensor conclusion as
full integral (9).

For `M = fractionalIdealsOff H T` and the accepted stable principal submodule, the
exact final premise still needed by
`exists_smooth_principal_correction_of_minus_annihilation` is its literal `h9`:
```
(Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
  (Submodule.Quotient.mk
    (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
      DKSW.QuotientLift.MinusClass c P) = 0.
```
A Fitting route to that premise therefore needs (i) Fitting membership for the
actual scaled lift and actual class module, (ii) the idèlic/ideal module
identification, and (iii) the missing integral/2-adic (and away-from-2) argument.
This is more specific than merely naming Ritter--Weiss; the compiled control shows
that (iii) cannot be discharged by formal tensor manipulation alone.

## Euler reading and `n = 1`

`ERH.LiteratureInputs.dyadic_theta_all_complex_readings`
(`New/LiteratureInputs/DyadicLValueDictionary.lean`, lines 75--79) supplies, under
its named `hη, S, hS, hq₁, hq₂, hz, hθ` premises,
```
∑ g, χg * θ(layerPlusEmb 2 E b g) = layerEulerReading ...
```
for every complex character, including the trivial one.  After the accepted local
valuation-to-divisor lemma, the exact next reading input is the character identity
```
∑ g, χg * d(v g) = ∑ g, χg * θ(layerPlusEmb 2 E b g).
```
A pointwise divisor/theta identity would imply it.  No such identity is proved here.
The dictionary's recursive New-source import closure was measured at 488 files and
315,638 lines, so rebuilding that chain would not be a small serial replay.

The primary text lines 461--464 explicitly restrict the displayed exponent argument
to `n ≥ 2` and cite classical Stickelberger when `n = 1`, equivalently `F = ℚ` in
this situation.  Neither the tensor control nor any interface here proves that case.

## Receipts and boundaries

Successful command, run serially from `.ultramath/smx4oslg0/m3/`:
```
lean -o DyadicTensorLoss.olean DyadicTensorLoss.lean \
  > DyadicTensorLoss.replay.log 2>&1
```
The five `#print axioms` outputs in the replay log list only the three standard
axioms above.  A token scan of the source found no `sorry`, `admit`, new `axiom`,
`opaque`, `unsafe`, or `native_decide`.

An attempted isolated replay of the generic Fitting module was stopped without
using any of its declarations: after a documented empty compatibility artifact for
the tuning-only `Lib/Speed.lean`, upstream `Lib/Adelic/Adeles/Basic.lean` failed on
Mathlib API drift (renamed `ite`/`dite` lemmas, `IsConcreteLE`, and
`ramificationIdx`).  `SourceBuild.out` and `build-logs/` preserve that failure.
There is no successful New-tree rebuild hidden behind this note.

All artifacts are local; no branch, push, publication, or git commit was made.
