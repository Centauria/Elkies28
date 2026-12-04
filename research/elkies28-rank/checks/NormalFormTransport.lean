import LowerBoundLocal

open WeierstrassCurve EllipticCurveRank

example : ¬ (WeierstrassCurve.elkies28 : Affine ℚ).IsCharNeTwoNF := by
  intro h
  have ha₁ := h.a₁
  norm_num [WeierstrassCurve.elkies28] at ha₁

example : ∃ C : VariableChange ℚ,
    (C • (WeierstrassCurve.elkies28 : Affine ℚ).toAffine).IsCharNeTwoNF := by
  exact ⟨(WeierstrassCurve.elkies28 : Affine ℚ).toCharNeTwoNF,
    (WeierstrassCurve.elkies28 : Affine ℚ).toCharNeTwoNF_spec⟩

#check @WeierstrassCurve.Affine.Point.equivVariableChange
#check @AddEquiv.toIntLinearEquiv

example (W : WeierstrassCurve ℚ) [W.IsElliptic] (C : VariableChange ℚ) :
    Module.finrank ℤ (C • W).toAffine.Point = Module.finrank ℤ W.toAffine.Point := by
  simpa using (WeierstrassCurve.Affine.Point.equivVariableChange W C).toIntLinearEquiv.finrank_eq
