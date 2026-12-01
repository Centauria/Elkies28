/-
Elkies28 — exact remaining Lean interface for the upper bound.

This file is NOT a proof of `rank_elkies28`.  It isolates, in Mathlib vocabulary and
against the pinned curve model, the two mathematical assertions that are still missing,
and proves that they give `finrank ℤ elkies28.Point ≤ 28` (hence `= 28` together with
the already compiled lower bound `28 ≤ finrank ℤ elkies28.Point`).

The curve model below is copied verbatim (same fields, same namespace) from
`FormalConjectures/Wikipedia/EllipticCurveRank.lean` at
commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, save for the proof of `Δ` (the
pinned file also proves it, by `rw [elkies28, Δ, b₂, b₄, b₆, b₈]; norm_num`).
-/
import Mathlib

namespace EllipticCurveRank
namespace WeierstrassCurve

open _root_.WeierstrassCurve

/-- The elliptic curve over ℚ of rank at least 28 found by Elkies in 2006. -/
def elkies28 : _root_.WeierstrassCurve.Affine ℚ where
  a₁ := 1
  a₂ := -1
  a₃ := 1
  a₄ := -20067762415575526585033208209338542750930230312178956502
  a₆ := 34481611795030556467032985690390720374855944359319180361266008296291939448732243429

theorem Δ_elkies28 : elkies28.Δ =
    2 ^ 15 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 *
    48463 * 20650099 * 315574902691581877528345013999136728634663121 *
    376018840263193489397987439236873583997122096511452343225772113000611087671413 := by
  rw [elkies28, Δ, b₂, b₄, b₆, b₈]; norm_num

instance elkies28IsElliptic : elkies28.IsElliptic where
  isUnit := by rw [Δ_elkies28]; norm_num

end WeierstrassCurve
end EllipticCurveRank

namespace OMA.Gap

open EllipticCurveRank

/-- The curve whose rank is at issue. -/
abbrev E : _root_.WeierstrassCurve.Affine ℚ := EllipticCurveRank.WeierstrassCurve.elkies28

/--
`g` of the Brumer–Kramer/KSW argument: the `𝔽₂`-dimension of the 2-torsion subgroup of
the ordinary ideal class group of `K`.  This is a real object: `ClassGroup (𝓞 K)` is
Mathlib's ideal class group, and `AddSubgroup.torsionBy _ 2` carries Mathlib's
`Module (ZMod 2)` instance.  (For the argument, `K` must be the cubic subfield of
`ℚ(E[2])`; that identification is itself an input, see the report.)
-/
noncomputable def classTorsionRank2 (K : Type*) [Field K] [NumberField K] : ℕ :=
  letI : Module (ZMod 2)
      (AddSubgroup.torsionBy (Additive (ClassGroup (NumberField.RingOfIntegers K))) 2) :=
    AddSubgroup.torsionBy.zmodModule
  Module.finrank (ZMod 2)
    (AddSubgroup.torsionBy (Additive (ClassGroup (NumberField.RingOfIntegers K))) 2)

/--
**The two mathematical inputs that are still missing.**

* `K` is a cubic number field (in the actual argument: the cubic subfield of `ℚ(E[2])`).
* `Sel` is the `𝔽₂`-vector space `Sel₂(E/ℚ)` of the 2-Selmer group; `descent_le` records
  `rank E(ℚ) ≤ dim Sel₂`, and `selmer_le_class_add_eight` records Brumer–Kramer
  (Duke 1977, Prop. 7.1) in the form used by Klagsbrun–Sherman–Weigandt
  (arXiv:1606.07178, Prop. 3.1): `dim Sel₂ ≤ g + u + n` with `u = 2` (Δ > 0) and
  `n = #Φ_m + Σ_{p ∈ Φ_a}(n_p − 1) = 4 + 2 = 6` for this curve.
* `class_le_twenty` records `g ≤ 20`, which is what the Belabas/BDF generation bound
  together with the verified 149155-row relation matrix (nullity 20) is supposed to give.

Nothing in Mathlib or in this repository currently proves `selmer_le_class_add_eight`
or `class_le_twenty` once `Sel` and `K` are the real objects.
-/
structure KSWUpperData where
  /-- the cubic field `K28` (a cubic subfield of `ℚ(E[2])`) -/
  K : Type*
  [fieldK : Field K]
  [numberFieldK : NumberField K]
  /-- the 2-Selmer `𝔽₂`-vector space of `E/ℚ` -/
  Sel : Type*
  [addSel : AddCommGroup Sel]
  [modSel : Module (ZMod 2) Sel]
  /-- `[K : ℚ] = 3` -/
  cubic : Module.finrank ℚ K = 3
  /-- `rank E(ℚ) ≤ dim Sel₂(E/ℚ)`, from the 2-descent exact sequence (needs `E(ℚ)[2] = 0`) -/
  descent_le : Module.finrank ℤ E.Point ≤ Module.finrank (ZMod 2) Sel
  /-- Brumer–Kramer / KSW: `dim Sel₂ ≤ g + u + n = g + 8` -/
  selmer_le_class_add_eight : Module.finrank (ZMod 2) Sel ≤ classTorsionRank2 K + 8
  /-- `g ≤ 20`: Bach–Belabas–BDF generation under GRH, plus the relation matrix -/
  class_le_twenty : classTorsionRank2 K ≤ 20

attribute [instance] KSWUpperData.fieldK KSWUpperData.numberFieldK
  KSWUpperData.addSel KSWUpperData.modSel

namespace KSWUpperData

/-- The conditional upper bound: `rank E(ℚ) ≤ 28`. -/
theorem rank_le (D : KSWUpperData) : Module.finrank ℤ E.Point ≤ 28 := by
  have h1 := D.descent_le
  have h2 := D.selmer_le_class_add_eight
  have h3 := D.class_le_twenty
  omega

/-- With the compiled lower bound `28 ≤ rank` this gives exact equality. -/
theorem rank_eq (D : KSWUpperData) (lower : 28 ≤ Module.finrank ℤ E.Point) :
    Module.finrank ℤ E.Point = 28 :=
  le_antisymm (rank_le D) lower

/-- The chain is tight: the known lower bound `28 ≤ rank` forces `g = 20` for any
instantiation of the interface.  In particular the input cannot be weakened to `g ≤ 19`:
that would contradict the compiled lower bound. -/
theorem classTorsionRank2_eq_twenty (D : KSWUpperData)
    (lower : 28 ≤ Module.finrank ℤ E.Point) :
    classTorsionRank2 D.K = 20 := by
  have h1 := D.descent_le
  have h2 := D.selmer_le_class_add_eight
  have h3 := D.class_le_twenty
  have h4 : Module.finrank ℤ E.Point = 28 := rank_eq D lower
  omega

/-- For any instantiation, `dim Sel₂ = 28`. -/
theorem selmerRank_eq_twentyeight (D : KSWUpperData)
    (lower : 28 ≤ Module.finrank ℤ E.Point) :
    Module.finrank (ZMod 2) D.Sel = 28 := by
  have h1 := D.descent_le
  have h2 := D.selmer_le_class_add_eight
  have h3 := D.class_le_twenty
  have h4 : Module.finrank ℤ E.Point = 28 := rank_eq D lower
  omega

end KSWUpperData

end OMA.Gap

-- Axiom report: every declaration above must depend only on the three standard axioms.
#print axioms OMA.Gap.KSWUpperData.rank_le
#print axioms OMA.Gap.KSWUpperData.rank_eq
#print axioms OMA.Gap.KSWUpperData.classTorsionRank2_eq_twenty
#print axioms OMA.Gap.KSWUpperData.selmerRank_eq_twentyeight
#print axioms EllipticCurveRank.WeierstrassCurve.elkies28IsElliptic
