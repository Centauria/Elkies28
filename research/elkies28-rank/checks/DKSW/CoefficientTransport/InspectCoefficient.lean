import MinusCoinduction

/-! Expanded signatures and axiom audit for the group-ring/minus dual dictionary. -/

open DKSW.Lemma421.Coefficient

set_option pp.universes true in
set_option pp.explicit true in
#check @UnitFrobeniusBasis.dualCoinductionEquiv

set_option pp.universes true in
set_option pp.explicit true in
#check @UnitFrobeniusBasis.dualCoinductionEquiv_naturality

set_option pp.universes true in
set_option pp.explicit true in
#check @groupRingDualCoinductionEquiv

set_option pp.universes true in
set_option pp.explicit true in
#check @minusGroupRingDualCoinductionEquiv

#print axioms DKSW.Lemma421.Coefficient.UnitFrobeniusBasis.dual_expansion
#print axioms DKSW.Lemma421.Coefficient.UnitFrobeniusBasis.trace_dual_mul_smul_liftEval
#print axioms DKSW.Lemma421.Coefficient.UnitFrobeniusBasis.lift
#print axioms DKSW.Lemma421.Coefficient.UnitFrobeniusBasis.restrict_lift
#print axioms DKSW.Lemma421.Coefficient.UnitFrobeniusBasis.lift_restrict
#print axioms DKSW.Lemma421.Coefficient.UnitFrobeniusBasis.dualCoinductionEquiv
#print axioms DKSW.Lemma421.Coefficient.UnitFrobeniusBasis.dualCoinductionEquiv_naturality
#print axioms DKSW.Lemma421.Coefficient.groupRingUnitBasis
#print axioms DKSW.Lemma421.Coefficient.groupRingDualCoinductionEquiv
#print axioms DKSW.Lemma421.Coefficient.minus_mk_single_eq_sign_smul_basis
#print axioms DKSW.Lemma421.Coefficient.minusGroupRingTrace_mul_inv_self
#print axioms DKSW.Lemma421.Coefficient.minusGroupRingTrace_dual_mul
#print axioms DKSW.Lemma421.Coefficient.minusGroupRingUnitBasis
#print axioms DKSW.Lemma421.Coefficient.minusGroupRingDualCoinductionEquiv
#print axioms DKSW.Lemma421.Coefficient.minusGroupRingDualCoinductionEquiv_apply
