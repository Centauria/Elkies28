import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup004_leaf00 : FlatLead.scan pivotAgreementCheck 3840 80 = true := by
  decide +kernel

private theorem agreementGroup004_leaf01 : FlatLead.scan pivotAgreementCheck 3920 80 = true := by
  decide +kernel

private theorem agreementGroup004_leaf02 : FlatLead.scan pivotAgreementCheck 4000 80 = true := by
  decide +kernel

private theorem agreementGroup004_leaf03 : FlatLead.scan pivotAgreementCheck 4080 80 = true := by
  decide +kernel

private theorem agreementGroup004_leaf04 : FlatLead.scan pivotAgreementCheck 4160 80 = true := by
  decide +kernel

private theorem agreementGroup004_leaf05 : FlatLead.scan pivotAgreementCheck 4240 80 = true := by
  decide +kernel

private theorem agreementGroup004_leaf06 : FlatLead.scan pivotAgreementCheck 4320 80 = true := by
  decide +kernel

private theorem agreementGroup004_leaf07 : FlatLead.scan pivotAgreementCheck 4400 80 = true := by
  decide +kernel

private theorem agreementGroup004_leaf08 : FlatLead.scan pivotAgreementCheck 4480 80 = true := by
  decide +kernel

private theorem agreementGroup004_leaf09 : FlatLead.scan pivotAgreementCheck 4560 80 = true := by
  decide +kernel

private theorem agreementGroup004_leaf10 : FlatLead.scan pivotAgreementCheck 4640 80 = true := by
  decide +kernel

private theorem agreementGroup004_leaf11 : FlatLead.scan pivotAgreementCheck 4720 80 = true := by
  decide +kernel

theorem agreementGroup004 : FlatLead.scan pivotAgreementCheck 3840 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 3840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 3840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 3840) (left := 80) (right := 160)
    agreementGroup004_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 3920) (left := 80) (right := 80)
    agreementGroup004_leaf01 agreementGroup004_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4080) (left := 80) (right := 160)
    agreementGroup004_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4160) (left := 80) (right := 80)
    agreementGroup004_leaf04 agreementGroup004_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4320) (left := 80) (right := 160)
    agreementGroup004_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4400) (left := 80) (right := 80)
    agreementGroup004_leaf07 agreementGroup004_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4560) (left := 80) (right := 160)
    agreementGroup004_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4640) (left := 80) (right := 80)
    agreementGroup004_leaf10 agreementGroup004_leaf11))))

end Elkies28.FinalProof
