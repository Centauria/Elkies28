import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup064_leaf00 : FlatLead.scan pivotAgreementCheck 61440 80 = true := by
  decide +kernel

private theorem agreementGroup064_leaf01 : FlatLead.scan pivotAgreementCheck 61520 80 = true := by
  decide +kernel

private theorem agreementGroup064_leaf02 : FlatLead.scan pivotAgreementCheck 61600 80 = true := by
  decide +kernel

private theorem agreementGroup064_leaf03 : FlatLead.scan pivotAgreementCheck 61680 80 = true := by
  decide +kernel

private theorem agreementGroup064_leaf04 : FlatLead.scan pivotAgreementCheck 61760 80 = true := by
  decide +kernel

private theorem agreementGroup064_leaf05 : FlatLead.scan pivotAgreementCheck 61840 80 = true := by
  decide +kernel

private theorem agreementGroup064_leaf06 : FlatLead.scan pivotAgreementCheck 61920 80 = true := by
  decide +kernel

private theorem agreementGroup064_leaf07 : FlatLead.scan pivotAgreementCheck 62000 80 = true := by
  decide +kernel

private theorem agreementGroup064_leaf08 : FlatLead.scan pivotAgreementCheck 62080 80 = true := by
  decide +kernel

private theorem agreementGroup064_leaf09 : FlatLead.scan pivotAgreementCheck 62160 80 = true := by
  decide +kernel

private theorem agreementGroup064_leaf10 : FlatLead.scan pivotAgreementCheck 62240 80 = true := by
  decide +kernel

private theorem agreementGroup064_leaf11 : FlatLead.scan pivotAgreementCheck 62320 80 = true := by
  decide +kernel

theorem agreementGroup064 : FlatLead.scan pivotAgreementCheck 61440 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 61440) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 61440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 61440) (left := 80) (right := 160)
    agreementGroup064_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 61520) (left := 80) (right := 80)
    agreementGroup064_leaf01 agreementGroup064_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 61680) (left := 80) (right := 160)
    agreementGroup064_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 61760) (left := 80) (right := 80)
    agreementGroup064_leaf04 agreementGroup064_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 61920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 61920) (left := 80) (right := 160)
    agreementGroup064_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62000) (left := 80) (right := 80)
    agreementGroup064_leaf07 agreementGroup064_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62160) (left := 80) (right := 160)
    agreementGroup064_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62240) (left := 80) (right := 80)
    agreementGroup064_leaf10 agreementGroup064_leaf11))))

end Elkies28.FinalProof
