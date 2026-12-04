/-
# m5 (direction d1): boundary and strike-force review of the norm-restricted Selmer model

Scope: this file audits the compiled chain

  `NormSquaredSelmer` (KummerNorm) → `NormRestrictedSelmer` (NormRestricted)
  → `rank_elkies28_le_normRestricted` (NormE28)

and settles four concrete questions.  It makes **no** claim about `rank_elkies28`.

(1) `norm_algebraMap_const`, `isSquare_pow_three_iff`,
    `const_class_mem_normSquaredSelmer_iff`:
    the algebraic norm of a constant square class is `c ^ 3` (`3` odd), so on the
    constant subgroup of `W.M = W.Aˣ/(W.Aˣ)²` the norm-square condition is exactly
    "`c` is a square".  Hence `NormSquaredSelmer` is not the whole of `W.M`.

(2) `valuationOfNeZero_neg_one`, `E28.neg_one_notMem_normSquaredSelmer`,
    `E28.neg_one_mem_selmerGroupA`, `E28.normRestricted_lt_selmerGroupA`:
    for the *actual* pinned curve the square class of the constant `-1` lies in
    Stoll's closed approximation `selmerGroupA` (it is a unit at every place, so every
    local condition is vacuous) but is not norm-square.  Therefore

        NormRestrictedSelmer  <  selmerGroupA        (strict)

    This needs no `Δ`-factorisation, no bad-prime enumeration and no class-group input:
    it is a strictness statement with content but no arithmetic.

(3) `Gain.card_selmer_eq`: the *exact* law of the gain,
    `|selmerGroupA| = |NormRestrictedSelmer| · |normImage|`.
    The norm-square condition therefore removes exactly `dim(norm image)` dimensions,
    and the norm image is a subgroup of `ℚ^×/(ℚ^×)²`, i.e. a base-field object: the
    gain can never exceed the number of rational `S`-unit square classes plus the
    `2`-torsion.  It is *not* a curve-dependent saving.

(4) `E28.card_normRestricted_mul_two_le`: on the real curve the gain is at least one,
    so `2 · |NormRestrictedSelmer| ≤ |selmerGroupA|`.

No `sorry`, no new axiom, no `native_decide`.
-/
import NormE28

set_option maxHeartbeats 800000

open WeierstrassCurve IsDedekindDomain NumberField

namespace Elkies28.NormBoundary

noncomputable section

/-! ## 1. The norm-square condition on constants -/

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

/-- `W.A = K[X]/(W.f)` is `3`-dimensional over `K`. -/
theorem finrank_A : Module.finrank K W.A = 3 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis W.f_ne_zero),
    AdjoinRoot.powerBasis_dim W.f_ne_zero, W.natDegree_f]

/-- The norm of a constant square class of the cubic algebra is `c ^ 3`. -/
theorem norm_algebraMap_const (c : K) :
    Algebra.norm K (algebraMap K W.A c) = c ^ 3 := by
  rw [Algebra.norm_algebraMap, finrank_A W]

/-- In a field, `c ^ 3` is a square iff `c` is.  (Oddness of `3` is exactly what makes
the constant `-1` a non-square witness.) -/
theorem isSquare_pow_three_iff (c : K) : IsSquare (c ^ 3) ↔ IsSquare c := by
  constructor
  · rintro ⟨z, hz⟩
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, by simp⟩
    · refine ⟨z / c, ?_⟩
      have hc3 : c ^ 3 = c * c ^ 2 := by ring
      rw [hc3] at hz
      field_simp
      linear_combination hz
  · rintro ⟨r, rfl⟩
    exact ⟨r ^ 3, by ring⟩

/-- **Characterisation of the norm-square condition on constants.**  The square class of
the constant `c ≠ 0` in `W.M` is norm-square iff `c` is a square.  So the condition is
not vacuous on the constant subgroup: every non-square constant is excluded. -/
theorem const_class_mem_normSquaredSelmer_iff {c : K} (hc : c ≠ 0) :
    (↑(Units.map (algebraMap K W.A).toMonoidHom (Units.mk0 c hc) : W.Aˣ) : W.M) ∈
        Elkies28.KummerNorm.NormSquaredSelmer W ↔ IsSquare c := by
  rw [Elkies28.KummerNorm.NormSquaredSelmer, MonoidHom.mem_ker, Units.modPow.map_mk,
    Units.modPow.mk_eq_one_iff_isSquare]
  have hval : ((Units.map (Algebra.norm K)
      (Units.map (algebraMap K W.A).toMonoidHom (Units.mk0 c hc)) : Kˣ) : K) = c ^ 3 := by
    rw [Units.coe_map]
    simp only [Units.coe_map, Units.val_mk0]
    exact norm_algebraMap_const W c
  rw [hval, isSquare_pow_three_iff]

/-! ## 2. The valuation of `-1` -/

/-- `-1` has valuation `1` at every place: the value group is torsion-free. -/
theorem valuationOfNeZero_neg_one {R : Type*} [CommRing R] [IsDedekindDomain R]
    {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]
    (w : HeightOneSpectrum R) :
    w.valuationOfNeZero (-1 : Lˣ) = 1 := by
  have hsq : w.valuationOfNeZero (-1 : Lˣ) * w.valuationOfNeZero (-1 : Lˣ) = 1 := by
    rw [← map_mul, show (-1 : Lˣ) * (-1) = 1 by simp, map_one]
  refine Multiplicative.toAdd.injective ?_
  have h := congrArg Multiplicative.toAdd hsq
  simp only [toAdd_mul, toAdd_one] at h ⊢
  omega

/-! ## 3. The pinned curve: `-1` is in the closed group but not norm-square -/

namespace E28

open ElkiesDescent Polynomial

theorem finrank_A_e28 : Module.finrank ℚ ElkiesDescent.e28Normal.A = 3 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis ElkiesDescent.e28Normal.f_ne_zero),
    AdjoinRoot.powerBasis_dim ElkiesDescent.e28Normal.f_ne_zero, ElkiesDescent.e28Normal.natDegree_f]

/-- The norm of the constant `-1` in the cubic algebra of the pinned curve is `-1`. -/
theorem norm_neg_one : Algebra.norm ℚ (algebraMap ℚ ElkiesDescent.e28Normal.A (-1)) = -1 := by
  rw [Algebra.norm_algebraMap, finrank_A_e28]
  norm_num

/-- The square class of the constant `-1` is **not** norm-square for the pinned curve. -/
theorem neg_one_notMem_normSquaredSelmer :
    (↑(Units.map (algebraMap ℚ ElkiesDescent.e28Normal.A).toMonoidHom
      (-1 : ℚˣ) : ElkiesDescent.e28Normal.Aˣ) : ElkiesDescent.e28Normal.M) ∉
      Elkies28.KummerNorm.NormSquaredSelmer ElkiesDescent.e28Normal := by
  intro h
  rw [Elkies28.KummerNorm.NormSquaredSelmer, MonoidHom.mem_ker, Units.modPow.map_mk,
    Units.modPow.mk_eq_one_iff_isSquare] at h
  obtain ⟨z, hz⟩ := h
  have hval : ((Units.map (Algebra.norm ℚ)
      ((Units.map (algebraMap ℚ ElkiesDescent.e28Normal.A).toMonoidHom
        (-1 : ℚˣ))) : ℚˣ) : ℚ) = -1 := by
    rw [Units.coe_map]
    simpa [Units.coe_map] using norm_neg_one
  rw [hval] at hz
  have hnn : 0 ≤ z * z := mul_self_nonneg z
  linarith

/-- The same class **is** in Stoll's closed Selmer approximation, for every `S`: it is a
unit at every place, so all local conditions are vacuous. -/
theorem neg_one_mem_selmerGroupA (S : Set (HeightOneSpectrum (𝓞 ℚ))) :
    (↑(Units.map (algebraMap ℚ ElkiesDescent.e28Normal.A).toMonoidHom (-1 : ℚˣ)) :
        ElkiesDescent.e28Normal.M) ∈
      ElkiesDescent.e28Normal.selmerGroupA (𝓞 ℚ) S := by
  rw [WeierstrassCurve.Affine.mem_selmerGroupA_unit_iff]
  intro p w _
  simp [valuationOfNeZero_neg_one]

/-- The norm restriction really is smaller than the closed approximation on the pinned
curve.  Purely algebraic: no `Δ`-factorisation, no class-group input. -/
theorem normRestricted_ne_selmerGroupA :
    Elkies28.KummerNorm.NormRestrictedSelmer (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) ≠
      ElkiesDescent.e28Normal.selmerGroupA (𝓞 ℚ) (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) := by
  intro h
  have hmem := neg_one_mem_selmerGroupA (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
  rw [← h] at hmem
  simp only [Elkies28.KummerNorm.NormRestrictedSelmer, Subgroup.mem_inf] at hmem
  exact neg_one_notMem_normSquaredSelmer hmem.1

/-- Strict inclusion form. -/
theorem normRestricted_lt_selmerGroupA :
    Elkies28.KummerNorm.NormRestrictedSelmer (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) <
      ElkiesDescent.e28Normal.selmerGroupA (𝓞 ℚ) (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
  lt_of_le_of_ne inf_le_right normRestricted_ne_selmerGroupA

end E28

/-! ## 4. The exact law of the gain -/

namespace Gain

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F]
  {W : Affine F} [W.IsElliptic] [W.IsCharNeTwoNF]
  {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
  (S : Set (HeightOneSpectrum R))

/-- The norm-square map on the closed Selmer approximation. -/
noncomputable def normOnSelmer : W.selmerGroupA R S →* Units.modPow F 2 :=
  (Units.modPow.map (Algebra.norm F) 2).comp (Subgroup.subtype _)

/-- Its kernel is exactly the norm-restricted subgroup (as a subgroup of `selmerGroupA`):
the object `NormRestrictedSelmer` really is `Sel ∩ ker(norm mod squares)`. -/
theorem ker_normOnSelmer :
    (normOnSelmer (W := W) (R := R) S).ker =
      (Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S).subgroupOf
        (W.selmerGroupA R S) := by
  ext x
  simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Elkies28.KummerNorm.NormRestrictedSelmer,
    Elkies28.KummerNorm.NormSquaredSelmer, Subgroup.mem_inf, x.2, and_true]
  rfl

theorem card_subgroupOf_normRestricted :
    Nat.card ((Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S).subgroupOf
        (W.selmerGroupA R S)) =
      Nat.card (Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S) :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (show Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S ≤
        W.selmerGroupA R S from inf_le_right)).toEquiv

/-- **The exact gain law.**  `|Sel| = |NormRestricted| · |normImage|`: the norm-square
condition removes exactly as many dimensions as the norm image has.  Since the norm
image lies in `F^×/(F^×)²` restricted to `S`-units, this is a base-field quantity, not a
curve-dependent saving. -/
theorem card_selmer_eq [Finite (W.selmerGroupA R S)] :
    Nat.card (W.selmerGroupA R S) =
      Nat.card (Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S) *
        Nat.card (normOnSelmer (W := W) (R := R) S).range := by
  have h : Nat.card (W.selmerGroupA R S) =
      Nat.card ((Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S).subgroupOf
          (W.selmerGroupA R S)) * Nat.card (normOnSelmer (W := W) (R := R) S).range := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
      (normOnSelmer (W := W) (R := R) S).ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange
        (normOnSelmer (W := W) (R := R) S)).toEquiv,
      ker_normOnSelmer, Nat.mul_comm]
  rw [h, card_subgroupOf_normRestricted]

end Gain

/-! ## 5. On the real curve the gain is at least one dimension -/

namespace E28

open ElkiesDescent

/-- The norm image is nontrivial on the pinned curve: it contains the norm class of the
constant `-1`, which is not `1`. -/
theorem two_le_card_normImage (S : Set (HeightOneSpectrum (𝓞 ℚ)))
    [Finite (ElkiesDescent.e28Normal.selmerGroupA (𝓞 ℚ) S)] :
    2 ≤ Nat.card (Gain.normOnSelmer (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ) S).range := by
  classical
  let x : ElkiesDescent.e28Normal.selmerGroupA (𝓞 ℚ) S :=
    ⟨↑(Units.map (algebraMap ℚ ElkiesDescent.e28Normal.A).toMonoidHom (-1 : ℚˣ)),
      neg_one_mem_selmerGroupA S⟩
  have hne : Gain.normOnSelmer (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ) S x ≠ 1 := by
    intro h
    have hker : x ∈ (Gain.normOnSelmer (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ) S).ker := h
    rw [Gain.ker_normOnSelmer] at hker
    exact neg_one_notMem_normSquaredSelmer
      (Subgroup.mem_subgroupOf.mp hker).1
  haveI : Finite (Gain.normOnSelmer (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ) S).range :=
    Finite.of_surjective (MonoidHom.rangeRestrict _) (MonoidHom.rangeRestrict_surjective _)
  haveI : Fintype (Gain.normOnSelmer (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ) S).range :=
    Fintype.ofFinite _
  have h2 : 1 < Nat.card (Gain.normOnSelmer (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ) S).range := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.one_lt_card_iff.mpr ⟨1, ⟨Gain.normOnSelmer (W := ElkiesDescent.e28Normal)
      (R := 𝓞 ℚ) S x, ⟨x, rfl⟩⟩, ?_⟩
    intro h
    exact hne (congrArg Subtype.val h).symm
  omega

/-- **Quantitative strictness on the pinned curve**: the norm-square condition removes at
least one dimension from the closed approximation. -/
theorem card_normRestricted_mul_two_le :
    2 * Nat.card (Elkies28.KummerNorm.NormRestrictedSelmer (W := ElkiesDescent.e28Normal)
        (R := 𝓞 ℚ) (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))) ≤
      Nat.card (ElkiesDescent.e28Normal.selmerGroupA (𝓞 ℚ)
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))) := by
  classical
  letI (p : ElkiesDescent.e28Normal.f.Factors) :
      Finite (ClassGroup (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))
  letI (p : ElkiesDescent.e28Normal.f.Factors) :
      IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))
  letI : Finite (ElkiesDescent.e28Normal.selmerGroupA (𝓞 ℚ)
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))) :=
    ElkiesDescent.e28Normal.finite_selmerGroupA (𝓞 ℚ) _ (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))
  have hgain := Gain.card_selmer_eq (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
  have h2 := two_le_card_normImage (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
  rw [hgain, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ h2

end E28

end

end Elkies28.NormBoundary


/-! ## 6. Exported descent-kernel check (item (iii) of the audit) -/

namespace Elkies28.NormBoundary

open WeierstrassCurve IsDedekindDomain NumberField ElkiesDescent

/-- The bounded Kummer map into the *smaller* group still has kernel exactly `2 • E(ℚ)`:
the norm restriction loses no points on the descent side, so `rank_le_normRestrictedDim`
is not weakened by the extra condition.  (The same computation is used, unexported,
inside `rank_le_normRestrictedDim`.) -/
theorem ker_normRestrictedMu :
    ∀ P : ElkiesDescent.e28Normal.Point,
      (Elkies28.KummerNorm.normRestrictedMu (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
          (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
          (fun _ hv => ElkiesDescent.e28Normal.isIntegralAt_of_notMem_badPrimes (𝓞 ℚ) hv)
          (fun _ hv => ElkiesDescent.e28Normal.valuation_discr_eq_one_of_notMem_badPrimes (𝓞 ℚ) hv)
          (fun x => K28NormForm.cubicX_no_rat_root x) P = 0) ↔
        ∃ Q : ElkiesDescent.e28Normal.Point, Q + Q = P := by
  intro P
  constructor
  · intro hP
    have hμ : ElkiesDescent.e28Normal.μ (.ofAdd P) = 1 := congrArg Subtype.val hP
    have hmem : Multiplicative.ofAdd P ∈
        (nsmulAddMonoidHom (α := ElkiesDescent.e28Normal.Point) 2).range.toSubgroup := by
      rw [← Affine.ker_μ_eq (W := ElkiesDescent.e28Normal)]
      exact hμ
    rw [Multiplicative.mem_toSubgroup, toAdd_ofAdd, AddMonoidHom.mem_range] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    exact ⟨Q, by simpa only [nsmulAddMonoidHom_apply, two_nsmul] using hQ⟩
  · rintro ⟨Q, hQ⟩
    have hμ : ElkiesDescent.e28Normal.μ (.ofAdd P) = 1 := by
      rw [← MonoidHom.mem_ker, Affine.ker_μ_eq (W := ElkiesDescent.e28Normal),
        Multiplicative.mem_toSubgroup, toAdd_ofAdd, AddMonoidHom.mem_range]
      exact ⟨Q, by simpa only [nsmulAddMonoidHom_apply, two_nsmul] using hQ⟩
    apply Subtype.ext
    exact hμ

end Elkies28.NormBoundary

/-! ## 7. Axiom audit: this file, and the imported chain -/

#print axioms Elkies28.NormBoundary.finrank_A
#print axioms Elkies28.NormBoundary.norm_algebraMap_const
#print axioms Elkies28.NormBoundary.isSquare_pow_three_iff
#print axioms Elkies28.NormBoundary.const_class_mem_normSquaredSelmer_iff
#print axioms Elkies28.NormBoundary.valuationOfNeZero_neg_one
#print axioms Elkies28.NormBoundary.E28.neg_one_notMem_normSquaredSelmer
#print axioms Elkies28.NormBoundary.E28.neg_one_mem_selmerGroupA
#print axioms Elkies28.NormBoundary.E28.normRestricted_ne_selmerGroupA
#print axioms Elkies28.NormBoundary.E28.normRestricted_lt_selmerGroupA
#print axioms Elkies28.NormBoundary.Gain.card_selmer_eq
#print axioms Elkies28.NormBoundary.E28.two_le_card_normImage
#print axioms Elkies28.NormBoundary.E28.card_normRestricted_mul_two_le
#print axioms Elkies28.NormBoundary.ker_normRestrictedMu
/-! Imported chain. -/
#print axioms Elkies28.KummerNorm.norm_Cx_sub_X_eval_f
#print axioms Elkies28.KummerNorm.μX_mem_normSquaredSelmer
#print axioms Elkies28.KummerNorm.range_μ_le_normRestricted
#print axioms Elkies28.KummerNorm.rank_le_normRestrictedDim
#print axioms Elkies28.E28Norm.rank_elkies28_le_normRestricted
#print axioms Elkies28.E28Norm.dimNormSel_ge_28
#print axioms Elkies28.E28Norm.rank_elkies28_eq_28_of_dim_le_28
#print axioms OMA.solution
#print axioms WeierstrassCurve.Affine.mem_selmerGroupA_unit_iff
