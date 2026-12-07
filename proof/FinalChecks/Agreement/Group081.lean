import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup081_leaf00 : FlatLead.scan pivotAgreementCheck 77760 80 = true := by
  decide +kernel

private theorem agreementGroup081_leaf01 : FlatLead.scan pivotAgreementCheck 77840 80 = true := by
  decide +kernel

private theorem agreementGroup081_leaf02 : FlatLead.scan pivotAgreementCheck 77920 80 = true := by
  decide +kernel

private theorem agreementGroup081_leaf03 : FlatLead.scan pivotAgreementCheck 78000 80 = true := by
  decide +kernel

private theorem agreementGroup081_leaf04 : FlatLead.scan pivotAgreementCheck 78080 80 = true := by
  decide +kernel

private theorem agreementGroup081_leaf05 : FlatLead.scan pivotAgreementCheck 78160 80 = true := by
  decide +kernel

private theorem agreementGroup081_leaf06 : FlatLead.scan pivotAgreementCheck 78240 80 = true := by
  decide +kernel

private theorem agreementGroup081_leaf07 : FlatLead.scan pivotAgreementCheck 78320 80 = true := by
  decide +kernel

private theorem agreementGroup081_leaf08 : FlatLead.scan pivotAgreementCheck 78400 80 = true := by
  decide +kernel

private theorem agreementGroup081_leaf09 : FlatLead.scan pivotAgreementCheck 78480 80 = true := by
  decide +kernel

private theorem agreementGroup081_leaf10 : FlatLead.scan pivotAgreementCheck 78560 80 = true := by
  decide +kernel

private theorem agreementGroup081_leaf11 : FlatLead.scan pivotAgreementCheck 78640 80 = true := by
  decide +kernel

theorem agreementGroup081 : FlatLead.scan pivotAgreementCheck 77760 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77760) (left := 80) (right := 160)
    agreementGroup081_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77840) (left := 80) (right := 80)
    agreementGroup081_leaf01 agreementGroup081_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78000) (left := 80) (right := 160)
    agreementGroup081_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78080) (left := 80) (right := 80)
    agreementGroup081_leaf04 agreementGroup081_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78240) (left := 80) (right := 160)
    agreementGroup081_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78320) (left := 80) (right := 80)
    agreementGroup081_leaf07 agreementGroup081_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78480) (left := 80) (right := 160)
    agreementGroup081_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78560) (left := 80) (right := 80)
    agreementGroup081_leaf10 agreementGroup081_leaf11))))

end Elkies28.FinalProof
