import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup074_leaf00 : FlatLead.scan pivotAgreementCheck 71040 80 = true := by
  decide +kernel

private theorem agreementGroup074_leaf01 : FlatLead.scan pivotAgreementCheck 71120 80 = true := by
  decide +kernel

private theorem agreementGroup074_leaf02 : FlatLead.scan pivotAgreementCheck 71200 80 = true := by
  decide +kernel

private theorem agreementGroup074_leaf03 : FlatLead.scan pivotAgreementCheck 71280 80 = true := by
  decide +kernel

private theorem agreementGroup074_leaf04 : FlatLead.scan pivotAgreementCheck 71360 80 = true := by
  decide +kernel

private theorem agreementGroup074_leaf05 : FlatLead.scan pivotAgreementCheck 71440 80 = true := by
  decide +kernel

private theorem agreementGroup074_leaf06 : FlatLead.scan pivotAgreementCheck 71520 80 = true := by
  decide +kernel

private theorem agreementGroup074_leaf07 : FlatLead.scan pivotAgreementCheck 71600 80 = true := by
  decide +kernel

private theorem agreementGroup074_leaf08 : FlatLead.scan pivotAgreementCheck 71680 80 = true := by
  decide +kernel

private theorem agreementGroup074_leaf09 : FlatLead.scan pivotAgreementCheck 71760 80 = true := by
  decide +kernel

private theorem agreementGroup074_leaf10 : FlatLead.scan pivotAgreementCheck 71840 80 = true := by
  decide +kernel

private theorem agreementGroup074_leaf11 : FlatLead.scan pivotAgreementCheck 71920 80 = true := by
  decide +kernel

theorem agreementGroup074 : FlatLead.scan pivotAgreementCheck 71040 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71040) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71040) (left := 80) (right := 160)
    agreementGroup074_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71120) (left := 80) (right := 80)
    agreementGroup074_leaf01 agreementGroup074_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71280) (left := 80) (right := 160)
    agreementGroup074_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71360) (left := 80) (right := 80)
    agreementGroup074_leaf04 agreementGroup074_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71520) (left := 80) (right := 160)
    agreementGroup074_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71600) (left := 80) (right := 80)
    agreementGroup074_leaf07 agreementGroup074_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71760) (left := 80) (right := 160)
    agreementGroup074_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71840) (left := 80) (right := 80)
    agreementGroup074_leaf10 agreementGroup074_leaf11))))

end Elkies28.FinalProof
