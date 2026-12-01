/-
# Unified pinned curve + Brumer–Kramer/KSW upper-bound interface  (direction I)

## Why this file exists

The two halves of the Elkies28 formalisation currently cannot be imported into the
same Lean file:

* the descent side `research/elkies28-rank/checks/LowerBoundLocal.lean` (compiled to
  `.scratch/descent-export/LowerBoundLocal.olean`, imported by `DescentToSelmer` and
  `NormalDescent`) declares `EllipticCurveRank.WeierstrassCurve.elkies28`;
* the upper-bound side `research/elkies28-rank/checks/UpperGapInterface.lean`
  (sha256 `9b8514dd2eb7aad90cc71bb4e8e93b8a59474930eb7e419808b964d3dba31818`)
  declares a *byte-identical* copy of the same curve, its `Δ` identity and its
  `IsElliptic` instance.

Lean rejects the combination; measured in this VM:

```
import DescentToSelmer
import UpperGapInterface
-- error: import UpperGapInterface failed, environment already contains
--   'EllipticCurveRank.WeierstrassCurve.elkies28' from LowerBoundLocal
```

So no file could contain both `ElkiesDescent.rank_elkies28_le_normalSelmer`
(the compiled 2-descent bound on the normal form) and `OMA.Gap.KSWUpperData`
(the interface for `rank ≤ 28`).  The duplicate declaration is exactly the defect:
the curve block carries no upper-bound-specific content.

## The patch

This file is `checks/UpperGapInterface.lean` **minus** its curve block
(`def elkies28`, `Δ_elkies28`, `elkies28IsElliptic`) and with `import LowerBoundLocal`
added.  Textually it is lines 41–136 of the original, unchanged.  The names
`OMA.Gap.E`, `OMA.Gap.classTorsionRank2`, `OMA.Gap.KSWUpperData` and the four theorems
`rank_le`, `rank_eq`, `classTorsionRank2_eq_twenty`, `selmerRank_eq_twentyeight` keep
their statements verbatim; `E` now denotes the single curve declared in
`LowerBoundLocal` (the same structure: `a₁=1, a₂=-1, a₃=1`, identical `a₄`, `a₆`).

The permanent fix upstream is to make one of the two files import the other (or to put
the pinned curve in one shared module); this file is the drop-in replacement for the
upper-bound side under the present tree, and it is what `K28SelmerAdapter.lean`
imports.
-/
import LowerBoundLocal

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
