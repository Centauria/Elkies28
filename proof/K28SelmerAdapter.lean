/-
# Direction I — one adapter: relation-matrix payload → `g ≤ 20` ⇒ `rank ≤ 28`

This file is the single formal adapter that joins the three compiled pieces of the
Elkies28 upper bound, with **no copies of the mathematics**:

* `UpperGapUnified.lean` (this directory): `checks/UpperGapInterface.lean` with its
  duplicate `elkies28` removed, so that it can be imported together with the descent
  side.  It supplies `OMA.Gap.classTorsionRank2`, `OMA.Gap.KSWUpperData`,
  `OMA.Gap.KSWUpperData.rank_le` and the pinned curve `OMA.Gap.E`.
* `ClassRankMatrix.lean` (`.scratch/smx3h3iol-review/matrix`): the linear algebra and
  `classRank_le_twenty_of_payload`, i.e. `hgen`/`hA`/`hk` ⇒ `dim_F2 C[2] ≤ 20` for the
  ordinary ideal class group `C = Additive (ClassGroup (𝓞 K))`.
* `K28Cubic.lean` (same directory): the concrete field `K28Cubic.K = AdjoinRoot hQ`,
  `finrank ℚ K = 3`, `NumberField K`, and the local copy `K28Cubic.classTorsionRank2`.
* `NormalDescent.lean` (`research/elkies28-rank/formal`): the compiled 2-descent bound
  `ElkiesDescent.rank_elkies28_le_normalSelmer` on the canonical normal form
  `e28Normal`, three standard axioms, no `sorry`.

What is proved here:

1. the definitional bridges `OMA.Gap.classTorsionRank2 = ClassCount.twoRank` of
   `Additive (ClassGroup (𝓞 K))` and `= K28Cubic.classTorsionRank2` — checked, not
   asserted (both are `rfl`, i.e. the interface really is the ordinary class group,
   not a relabelled surrogate);
2. `classTorsionRank2_le_twenty_K28`: the payload data at `K28Cubic.K` gives
   `g ≤ 20` for the *interface's* `g`;
3. `rank_le_twentyeight_of_bk`: with `Sel` instantiated as the **actual normal-form
   Selmer group** `Additive (e28Normal.selmerGroupA (𝓞 ℚ) (e28Normal.badPrimes (𝓞 ℚ)))`,
   descent from `NormalDescent`, Brumer–Kramer entered as the explicit hypothesis
   `bk : dim Sel ≤ g + 8`, one gets `rank E(ℚ) ≤ 28` for the pinned curve;
4. `rank_eq_twentyeight_of_payload`: the same with the compiled lower bound
   `OMA.solution` discharged, so only `hgen`, `hA`, `hk`, `bk` remain as inputs;
   `bk_constant_ge_eight`: any bound `dim Sel ≤ g + c` of Brumer–Kramer shape must have
   `c ≥ 8`, unconditionally — the chain is tight and its constant is forced;
5. exact algebra distinguishing `C[2]` from `C/2C`, with negative controls: the
   reduction `C → C/2C` has kernel `2C`, *not* `C[2]`, and the canonical composite
   `C[2] → C/2C` is zero for `C = ZMod 4` but injective for `C = ZMod 2`.  The only
   bridge used between the two is the dimension identity.

Still external (explicit hypotheses, not proved here — see `REPORT.md`):

* `hgen` (generation of `C/2C` by the 92,638 degree-one prime classes; QGRH/BDF),
* `hA` (the 149,155 principal-ideal relations, verified in PARI/GP outside Lean),
* `hk` (the M4RI rank certificate `92618 ≤ rank (A mod 2)`),
* `bk` (Brumer–Kramer/KSW `dim Sel₂ ≤ g + 8`, *not* in Mathlib).  Note that `bk` as
  stated below is an inequality for the *closed* Selmer approximation
  `e28Normal.selmerGroupA`, so it packages two inputs: identifying that group with
  `Sel₂(E/ℚ)` of the pinned curve, and Brumer–Kramer Prop. 7.1 / KSW Prop. 3.1.  The
  inequality direction needed for the rank bound (`rank ≤ dim Sel`) *is* proved
  (`NormalDescent`); the identification is not.
* and the arithmetic identification of `K28Cubic.K` with the Brumer–Kramer field of
  the pinned curve (it is *not* claimed: `bk` is stated at `K28Cubic.K`).
-/
import UpperGapUnified
import ClassRankMatrix
import K28Cubic
import NormalDescent

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.checkUnivs false

open WeierstrassCurve EllipticCurveRank NumberField

namespace Elkies28.K28Adapter

noncomputable section

/-! ## 1. Definitional bridges: the interface quantity *is* the ordinary class group -/

/-- `OMA.Gap.classTorsionRank2` is definitionally `dim_F2 Cl(𝓞 L)[2]` computed by
`Elkies28.ClassCount.twoRank` with the same `ZMod 2` instance. -/
theorem classTorsionRank2_eq_twoRank (L : Type*) [Field L] [NumberField L] :
    OMA.Gap.classTorsionRank2 L =
      ClassCount.twoRank (Additive (ClassGroup (NumberField.RingOfIntegers L))) := rfl

/-- The local copy in `K28Cubic` is the interface's definition (checked by `rfl`). -/
theorem classTorsionRank2_eq_K28Cubic (L : Type*) [Field L] [NumberField L] :
    OMA.Gap.classTorsionRank2 L = K28Cubic.classTorsionRank2 L := rfl

/-- The same bridge at the concrete field, in the direction used downstream. -/
theorem classTorsionRank2_K28_eq_twoRank :
    OMA.Gap.classTorsionRank2 K28Cubic.K =
      ClassCount.twoRank (Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))) :=
  classTorsionRank2_eq_twoRank K28Cubic.K

/-! ## 2. The payload hypothesis gives `g ≤ 20` at the interface's own `g` -/

/-- **`g ≤ 20` for `K28Cubic.K`.**  The hypothesis bundle is exactly the one produced
by the external computation: a family of 92,638 classes generating `C/2C`
(`hgen`), a 149,155-row integer relation matrix (`hA`) and the rank certificate
(`hk`).  Nothing else is assumed about `K`. -/
theorem classTorsionRank2_le_twenty_K28
    (f : Fin 92638 → Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K)))
    (hgen : F2Duality.twoSpan
      (Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))) (Set.range f) = ⊤)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : 92618 ≤ (A.map (Int.castRingHom (ZMod 2))).rank) :
    OMA.Gap.classTorsionRank2 K28Cubic.K ≤ 20 := by
  rw [classTorsionRank2_K28_eq_twoRank]
  exact ClassRankMatrix.classRank_le_twenty_of_payload K28Cubic.K f hgen A hA hk

/-! ## 3. The Selmer side: `Sel` really is the normal-form Selmer group -/

/-- The `F_2`-space that `NormalDescent` controls: the closed Kummer/Selmer
approximation of the canonical characteristic-not-two normal form `e28Normal`, i.e.
`Sel₂` of the pinned curve after the weight-2 variable change. -/
noncomputable abbrev NormalSel : Type :=
  Additive (ElkiesDescent.e28Normal.selmerGroupA (𝓞 ℚ)
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)))

instance normalSelAddCommGroup : AddCommGroup NormalSel := inferInstance

/-- `e28Normal` is in characteristic not two (the `local instance` of
`NormalDescent.lean` is not exported, so it is re-established here). -/
instance e28Normal_isCharNeTwoNF : ElkiesDescent.e28Normal.IsCharNeTwoNF := by
  unfold ElkiesDescent.e28Normal
  exact WeierstrassCurve.toCharNeTwoNF_spec _

/-- The `ZMod 2`-module structure on the normal-form Selmer group. -/
noncomputable instance normalSelModule : Module (ZMod 2) NormalSel :=
  ElkiesDescent.selmerZMod2Module (W := ElkiesDescent.e28Normal) (R := (𝓞 ℚ))
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))

/-- **The assembled `KSWUpperData` concrete at `K28Cubic.K` and at the real normal-form
Selmer space.**  `cubic` is `K28Cubic.finrank_K`, `descent_le` is the compiled
`NormalDescent` theorem, `class_le_twenty` is the payload bound of §2, and the
Brumer–Kramer step stays an explicit hypothesis. -/
noncomputable def kswUpperData_normalSel
    (f : Fin 92638 → Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K)))
    (hgen : F2Duality.twoSpan
      (Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))) (Set.range f) = ⊤)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : 92618 ≤ (A.map (Int.castRingHom (ZMod 2))).rank)
    (bk : Module.finrank (ZMod 2) NormalSel ≤
      OMA.Gap.classTorsionRank2 K28Cubic.K + 8) :
    OMA.Gap.KSWUpperData where
  K := K28Cubic.K
  Sel := NormalSel
  cubic := K28Cubic.finrank_K
  descent_le := ElkiesDescent.rank_elkies28_le_normalSelmer
  selmer_le_class_add_eight := bk
  class_le_twenty := classTorsionRank2_le_twenty_K28 f hgen A hA hk

/-- **The conditional upper bound at the pinned curve**: `rank E(ℚ) ≤ 28`. -/
theorem rank_le_twentyeight_of_bk
    (f : Fin 92638 → Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K)))
    (hgen : F2Duality.twoSpan
      (Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))) (Set.range f) = ⊤)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : 92618 ≤ (A.map (Int.castRingHom (ZMod 2))).rank)
    (bk : Module.finrank (ZMod 2) NormalSel ≤
      OMA.Gap.classTorsionRank2 K28Cubic.K + 8) :
    Module.finrank ℤ OMA.Gap.E.Point ≤ 28 :=
  OMA.Gap.KSWUpperData.rank_le (kswUpperData_normalSel f hgen A hA hk bk)

/-- With the compiled lower bound `28 ≤ rank` the inequality is an equality. -/
theorem rank_eq_twentyeight_of_bk
    (f : Fin 92638 → Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K)))
    (hgen : F2Duality.twoSpan
      (Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))) (Set.range f) = ⊤)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : 92618 ≤ (A.map (Int.castRingHom (ZMod 2))).rank)
    (bk : Module.finrank (ZMod 2) NormalSel ≤
      OMA.Gap.classTorsionRank2 K28Cubic.K + 8)
    (lower : 28 ≤ Module.finrank ℤ OMA.Gap.E.Point) :
    Module.finrank ℤ OMA.Gap.E.Point = 28 :=
  le_antisymm (rank_le_twentyeight_of_bk f hgen A hA hk bk) lower

/-- **Tightness / consistency check.**  If the lower bound holds, the chain forces
`g = 20` and `dim Sel = 28`: the hypotheses cannot all be satisfied by a weaker class
group bound.  (This is the interface's own sharpness statement, transported to the
concrete `K28Cubic.K` and normal-form Selmer space.) -/
theorem g_eq_twenty_and_selmer_eq_twentyeight
    (f : Fin 92638 → Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K)))
    (hgen : F2Duality.twoSpan
      (Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))) (Set.range f) = ⊤)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : 92618 ≤ (A.map (Int.castRingHom (ZMod 2))).rank)
    (bk : Module.finrank (ZMod 2) NormalSel ≤
      OMA.Gap.classTorsionRank2 K28Cubic.K + 8)
    (lower : 28 ≤ Module.finrank ℤ OMA.Gap.E.Point) :
    OMA.Gap.classTorsionRank2 K28Cubic.K = 20 ∧
      Module.finrank (ZMod 2) NormalSel = 28 :=
  let D := kswUpperData_normalSel f hgen A hA hk bk
  ⟨OMA.Gap.KSWUpperData.classTorsionRank2_eq_twenty D lower,
    OMA.Gap.KSWUpperData.selmerRank_eq_twentyeight D lower⟩

/-- **The upper bound with the compiled lower bound discharged.**  `lower` is
`OMA.solution` (`research/elkies28-rank/checks/LowerBoundLocal.lean`, axioms
`propext/Classical.choice/Quot.sound`), so this version depends only on the external
payload data and on the Brumer–Kramer inequality. -/
theorem rank_eq_twentyeight_of_payload
    (f : Fin 92638 → Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K)))
    (hgen : F2Duality.twoSpan
      (Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))) (Set.range f) = ⊤)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : 92618 ≤ (A.map (Int.castRingHom (ZMod 2))).rank)
    (bk : Module.finrank (ZMod 2) NormalSel ≤
      OMA.Gap.classTorsionRank2 K28Cubic.K + 8) :
    Module.finrank ℤ OMA.Gap.E.Point = 28 :=
  rank_eq_twentyeight_of_bk f hgen A hA hk bk OMA.solution

/-- **The constant `8` in Brumer–Kramer is forced.**  Suppose the payload hypotheses hold
and the normal-form Selmer group satisfies *any* inequality of the shape
`dim Sel₂ ≤ g + c` (with `g = dim_F2 Cl(𝓞 K28)[2]` for the concretely constructed
`K28Cubic.K`).  Then `8 ≤ c`, unconditionally: `28 ≤ rank E(ℚ) ≤ dim Sel₂ ≤ g + c ≤ 20 + c`.
So `g + u + n = 20 + 2 + 6` is not an artifact of the chain; no smaller additive
constant is consistent with the compiled lower bound. -/
theorem bk_constant_ge_eight
    (f : Fin 92638 → Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K)))
    (hgen : F2Duality.twoSpan
      (Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))) (Set.range f) = ⊤)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : 92618 ≤ (A.map (Int.castRingHom (ZMod 2))).rank)
    (c : ℕ)
    (hc : Module.finrank (ZMod 2) NormalSel ≤
      OMA.Gap.classTorsionRank2 K28Cubic.K + c) :
    8 ≤ c := by
  have hg : OMA.Gap.classTorsionRank2 K28Cubic.K ≤ 20 :=
    classTorsionRank2_le_twenty_K28 f hgen A hA hk
  have hdescent : Module.finrank ℤ OMA.Gap.E.Point ≤ Module.finrank (ZMod 2) NormalSel :=
    ElkiesDescent.rank_elkies28_le_normalSelmer
  have hlower : 28 ≤ Module.finrank ℤ OMA.Gap.E.Point := OMA.solution
  omega

/-! ## 4. Exact algebra: `C[2]` versus `C/2C` (what the matrix does and does not give)

The matrix lives in `C/2C`: `hA` kills `f` in `C`, so `A mod 2` kills the images of `f`
in `C/2C`.  The conclusion is about `C[2]`.  The two are related **only** by the
dimension identity below; there is no canonical isomorphism, as the controls show.
-/

section ExactAlgebra

variable (C : Type*) [AddCommGroup C]

/-- The kernel of the doubling map is the 2-torsion `C[2]`. -/
theorem ker_twoMap_eq_twoTorsion :
    (TwoRankQuotient.twoMap C).ker = ClassCount.twoTorsion C :=
  TwoRankQuotient.twoMap_ker C

/-- The kernel of the reduction `C → C/2C` is `2C`, **not** `C[2]`. -/
theorem ker_mk'_eq_range_twoMap :
    (QuotientAddGroup.mk' (TwoRankQuotient.twoMap C).range).ker =
      (TwoRankQuotient.twoMap C).range :=
  QuotientAddGroup.ker_mk' _

/-- The one genuine bridge: for finite `C`, `dim_F2 (C/2C) = dim_F2 C[2]`. -/
theorem finrank_quotient_eq_twoRank [Fintype C] :
    letI : Module (ZMod 2) (C ⧸ (TwoRankQuotient.twoMap C).range) :=
      QuotientAddGroup.zmodModule (fun x => ⟨x, rfl⟩)
    Module.finrank (ZMod 2) (C ⧸ (TwoRankQuotient.twoMap C).range) = ClassCount.twoRank C :=
  TwoRankQuotient.finrank_quotient_range_eq_twoRank C

end ExactAlgebra

/-- **Control A (`C = ZMod 2`).**  The reduction does not kill 2-torsion: here
`C[2] = ⊤` while `2C = ⊥`.  So there is no inclusion `C[2] ⊆ 2C` in general, and no
map "relations in `C/2C` ⇒ elements of `C[2]`" to be had. -/
theorem twoTorsion_eq_top_range_twoMap_eq_bot :
    ClassCount.twoTorsion (ZMod 2) = ⊤ ∧ (TwoRankQuotient.twoMap (ZMod 2)).range = ⊥ := by
  refine ⟨ClassCount.twoTorsion_eq_top_of_zmod_two (ZMod 2), ?_⟩
  rw [eq_bot_iff]
  rintro x ⟨y, rfl⟩
  show (TwoRankQuotient.twoMap (ZMod 2)) y = 0
  rw [TwoRankQuotient.twoMap_apply, nsmul_eq_mul,
    CharP.cast_eq_zero (ZMod 2) 2, zero_mul]

/-- **Control B (`C = ZMod 4`).**  At the other extreme the 2-torsion *is* `2C`, so the
canonical composite `C[2] → C → C/2C` is the zero map — again no information flows,
even though `dim C[2] = dim C/2C = 1`.  Hence the dimension identity, not any canonical
map, is what carries the matrix bound from `Cl/2Cl` to `Cl[2]`. -/
theorem zmod_four_twoTorsion_eq_range_twoMap :
    ClassCount.twoTorsion (ZMod 4) = (TwoRankQuotient.twoMap (ZMod 4)).range := by
  ext x
  constructor
  · intro hx
    have hx' : (x : ZMod 4) ∈ ({0, 2} : Set (ZMod 4)) := by
      rwa [← ClassCount.twoTorsion_zmod_four_eq]
    rcases hx' with h | h
    · exact ⟨0, by rw [h]; simp [TwoRankQuotient.twoMap_apply]⟩
    · exact ⟨1, by rw [h]; decide⟩
  · rintro ⟨y, rfl⟩
    show (TwoRankQuotient.twoMap (ZMod 4)) y ∈ (ClassCount.twoTorsion (ZMod 4) : Set (ZMod 4))
    rw [ClassCount.twoTorsion_zmod_four_eq]
    fin_cases y <;> decide

/-! ### Axiom audit -/

#print axioms Elkies28.K28Adapter.classTorsionRank2_eq_twoRank
#print axioms Elkies28.K28Adapter.classTorsionRank2_eq_K28Cubic
#print axioms Elkies28.K28Adapter.classTorsionRank2_le_twenty_K28
#print axioms Elkies28.K28Adapter.kswUpperData_normalSel
#print axioms Elkies28.K28Adapter.rank_le_twentyeight_of_bk
#print axioms Elkies28.K28Adapter.rank_eq_twentyeight_of_bk
#print axioms Elkies28.K28Adapter.g_eq_twenty_and_selmer_eq_twentyeight
#print axioms Elkies28.K28Adapter.rank_eq_twentyeight_of_payload
#print axioms Elkies28.K28Adapter.bk_constant_ge_eight
#print axioms Elkies28.K28Adapter.ker_twoMap_eq_twoTorsion
#print axioms Elkies28.K28Adapter.ker_mk'_eq_range_twoMap
#print axioms Elkies28.K28Adapter.finrank_quotient_eq_twoRank
#print axioms Elkies28.K28Adapter.twoTorsion_eq_top_range_twoMap_eq_bot
#print axioms Elkies28.K28Adapter.zmod_four_twoTorsion_eq_range_twoMap

end

end Elkies28.K28Adapter
