import NormRestricted
import K28NormalBridge

open WeierstrassCurve EllipticCurveRank NumberField

namespace Elkies28.E28Norm

noncomputable abbrev NormSel : Type :=
  Additive (Elkies28.KummerNorm.NormRestrictedSelmer
    (W := ElkiesDescent.e28Normal) (R := (𝓞 ℚ))
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)))

noncomputable def dimNormSel : ℕ :=
  letI : Module (ZMod 2) NormSel :=
    Elkies28.KummerNorm.normRestrictedZMod2Module
      (W := ElkiesDescent.e28Normal) (R := (𝓞 ℚ))
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
  Module.finrank (ZMod 2) NormSel

instance : ElkiesDescent.e28Normal.IsCharNeTwoNF := by
  unfold ElkiesDescent.e28Normal
  exact WeierstrassCurve.toCharNeTwoNF_spec _

/-- The rank of the pinned Elkies curve is controlled by the finite norm-square
restriction of Stoll's closed approximation. This is the correct arithmetic geometry
needed next; it is not an assertion that the full closed group is canonical Sel2. -/
theorem rank_elkies28_le_normRestricted :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ dimNormSel := by
  letI (p : ElkiesDescent.e28Normal.f.Factors) :
      Finite (ClassGroup (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))
  letI (p : ElkiesDescent.e28Normal.f.Factors) :
      IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))
  have hno : ∀ x : ℚ, ElkiesDescent.e28Normal.f.eval x ≠ 0 := by
    intro x
    exact K28NormForm.cubicX_no_rat_root x
  have hrestrict := Elkies28.KummerNorm.rank_le_normRestrictedDim
    (W := ElkiesDescent.e28Normal) (R := (𝓞 ℚ))
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
    (fun _ hv => ElkiesDescent.e28Normal.isIntegralAt_of_notMem_badPrimes (𝓞 ℚ) hv)
    (fun _ hv => ElkiesDescent.e28Normal.valuation_discr_eq_one_of_notMem_badPrimes (𝓞 ℚ) hv)
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)) hno
  have heq : Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point =
      Module.finrank ℤ ElkiesDescent.e28Normal.Point :=
    (WeierstrassCurve.Affine.Point.equivVariableChange (WeierstrassCurve.elkies28 : Affine ℚ)
      WeierstrassCurve.elkies28.toCharNeTwoNF).toIntLinearEquiv.finrank_eq.symm
  exact heq.trans_le hrestrict

#print axioms Elkies28.E28Norm.rank_elkies28_le_normRestricted

end Elkies28.E28Norm

namespace Elkies28.E28Norm

/-- The known lower bound remains visible after adding the norm-square condition. -/
theorem dimNormSel_ge_28 : 28 ≤ Elkies28.E28Norm.dimNormSel :=
  OMA.solution.trans Elkies28.E28Norm.rank_elkies28_le_normRestricted

/-- The remaining numerical-input form is exactly numerical, not descent bookkeeping. -/
theorem rank_elkies28_eq_28_of_dim_le_28 (h : Elkies28.E28Norm.dimNormSel ≤ 28) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  le_antisymm (Elkies28.E28Norm.rank_elkies28_le_normRestricted.trans h) OMA.solution

#print axioms Elkies28.E28Norm.dimNormSel_ge_28
#print axioms Elkies28.E28Norm.rank_elkies28_eq_28_of_dim_le_28

end Elkies28.E28Norm
