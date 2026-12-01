import DescentToSelmer

open WeierstrassCurve EllipticCurveRank NumberField

namespace ElkiesDescent

noncomputable abbrev e28Normal : Affine ℚ :=
  (WeierstrassCurve.elkies28 : Affine ℚ).toCharNeTwoNF •
    (WeierstrassCurve.elkies28 : Affine ℚ)

local instance e28Normal_isCharNF : e28Normal.IsCharNeTwoNF := by
  unfold e28Normal
  exact WeierstrassCurve.toCharNeTwoNF_spec _

/-- The rank of the original Elkies model is bounded by the dimension of the closed
Kummer/Selmer approximation on its canonical characteristic-not-two normalization.
No numeric Selmer bound, class-group bound or Brumer–Kramer identification is asserted. -/
theorem rank_elkies28_le_normalSelmer :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point ≤
    letI : Module (ZMod 2)
        (Additive (e28Normal.selmerGroupA (𝓞 ℚ) (e28Normal.badPrimes (𝓞 ℚ)))) :=
      selmerZMod2Module (W := e28Normal) (R := (𝓞 ℚ)) (e28Normal.badPrimes (𝓞 ℚ))
    Module.finrank (ZMod 2)
      (Additive (e28Normal.selmerGroupA (𝓞 ℚ) (e28Normal.badPrimes (𝓞 ℚ)))) := by
  letI (p : e28Normal.f.Factors) :
      Finite (ClassGroup (e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))
  letI (p : e28Normal.f.Factors) :
      IsMulFG (e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))
  have hdescent := finrank_le_selmer_F2 (W := e28Normal) (R := (𝓞 ℚ))
    (e28Normal.badPrimes (𝓞 ℚ))
    (fun _ hv ↦ e28Normal.isIntegralAt_of_notMem_badPrimes (𝓞 ℚ) hv)
    (fun _ hv ↦ e28Normal.valuation_discr_eq_one_of_notMem_badPrimes (𝓞 ℚ) hv)
    (e28Normal.finite_badPrimes (𝓞 ℚ))
  have hEq : Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point =
      Module.finrank ℤ e28Normal.Point :=
    (WeierstrassCurve.Affine.Point.equivVariableChange
      (WeierstrassCurve.elkies28 : Affine ℚ)
      (WeierstrassCurve.elkies28.toCharNeTwoNF)).toIntLinearEquiv.finrank_eq.symm
  exact hEq.trans_le hdescent

#print axioms ElkiesDescent.rank_elkies28_le_normalSelmer

end ElkiesDescent
