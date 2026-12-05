import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup085_leaf00 : FlatLead.scan pivotAgreementCheck 81600 80 = true := by
  decide +kernel

private theorem agreementGroup085_leaf01 : FlatLead.scan pivotAgreementCheck 81680 80 = true := by
  decide +kernel

private theorem agreementGroup085_leaf02 : FlatLead.scan pivotAgreementCheck 81760 80 = true := by
  decide +kernel

private theorem agreementGroup085_leaf03 : FlatLead.scan pivotAgreementCheck 81840 80 = true := by
  decide +kernel

private theorem agreementGroup085_leaf04 : FlatLead.scan pivotAgreementCheck 81920 80 = true := by
  decide +kernel

private theorem agreementGroup085_leaf05 : FlatLead.scan pivotAgreementCheck 82000 80 = true := by
  decide +kernel

private theorem agreementGroup085_leaf06 : FlatLead.scan pivotAgreementCheck 82080 80 = true := by
  decide +kernel

private theorem agreementGroup085_leaf07 : FlatLead.scan pivotAgreementCheck 82160 80 = true := by
  decide +kernel

private theorem agreementGroup085_leaf08 : FlatLead.scan pivotAgreementCheck 82240 80 = true := by
  decide +kernel

private theorem agreementGroup085_leaf09 : FlatLead.scan pivotAgreementCheck 82320 80 = true := by
  decide +kernel

private theorem agreementGroup085_leaf10 : FlatLead.scan pivotAgreementCheck 82400 80 = true := by
  decide +kernel

private theorem agreementGroup085_leaf11 : FlatLead.scan pivotAgreementCheck 82480 80 = true := by
  decide +kernel

theorem agreementGroup085 : FlatLead.scan pivotAgreementCheck 81600 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81600) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81600) (left := 80) (right := 160)
    agreementGroup085_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81680) (left := 80) (right := 80)
    agreementGroup085_leaf01 agreementGroup085_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81840) (left := 80) (right := 160)
    agreementGroup085_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81920) (left := 80) (right := 80)
    agreementGroup085_leaf04 agreementGroup085_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82080) (left := 80) (right := 160)
    agreementGroup085_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82160) (left := 80) (right := 80)
    agreementGroup085_leaf07 agreementGroup085_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82320) (left := 80) (right := 160)
    agreementGroup085_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82400) (left := 80) (right := 80)
    agreementGroup085_leaf10 agreementGroup085_leaf11))))

end Elkies28.FinalProof
