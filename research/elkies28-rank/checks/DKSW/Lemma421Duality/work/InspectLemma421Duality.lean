import Lemma421Sequence

/-! Expanded signatures and axiom reports for the new Lemma 4.21 work. -/

open DKSW.Lemma421

set_option pp.universes true in
set_option pp.explicit true in
#check @transposeCokerExtEquiv

set_option pp.universes true in
set_option pp.explicit true in
#check @torsionExtCharacterModuleAddEquiv

set_option pp.universes true in
set_option pp.explicit true in
#check @finiteExtTorsionCharacterModuleAddEquiv

set_option pp.universes true in
set_option pp.explicit true in
#check @transposeCokerAddTorsionCharacterModuleAddEquiv

set_option pp.universes true in
set_option pp.explicit true in
#check @shortExact_torsionDualSelmerMap_transposeProjection

#print axioms DKSW.Lemma421.exact_intToRat_ratToCircle
#print axioms DKSW.Lemma421.rationalCircleShortExact
#print axioms DKSW.Lemma421.hom_rat_eq_zero_of_torsion
#print axioms DKSW.Lemma421.presentationConnectingAdd_eq_zero_iff
#print axioms DKSW.Lemma421.presentationConnectingAdd_surjective
#print axioms DKSW.Lemma421.transposeCokerExtEquiv
#print axioms DKSW.Lemma421.torsionDualConnectingAdd_surjective
#print axioms DKSW.Lemma421.torsionDualConnectingAdd_injective
#print axioms DKSW.Lemma421.torsionCharacterExtAddEquiv
#print axioms DKSW.Lemma421.torsionExtCharacterModuleAddEquiv
#print axioms DKSW.Lemma421.extRestrictionToTorsion_injective
#print axioms DKSW.Lemma421.extRestrictionToTorsion_surjective
#print axioms DKSW.Lemma421.extTorsionRestrictionAddEquiv
#print axioms DKSW.Lemma421.torsionSubmodule_isAddTorsion
#print axioms DKSW.Lemma421.finiteExtTorsionCharacterModuleAddEquiv
#print axioms DKSW.Lemma421.transposeCokerTorsionCharacterModuleAddEquiv
#print axioms DKSW.Lemma421.transposeCokerAddTorsionCharacterModuleAddEquiv
#print axioms DKSW.Lemma421.shortExact_torsionDualSelmerMap_transposeProjection
