import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup026_leaf00 : FlatLead.scan pivotAgreementCheck 24960 80 = true := by
  decide +kernel

private theorem agreementGroup026_leaf01 : FlatLead.scan pivotAgreementCheck 25040 80 = true := by
  decide +kernel

private theorem agreementGroup026_leaf02 : FlatLead.scan pivotAgreementCheck 25120 80 = true := by
  decide +kernel

private theorem agreementGroup026_leaf03 : FlatLead.scan pivotAgreementCheck 25200 80 = true := by
  decide +kernel

private theorem agreementGroup026_leaf04 : FlatLead.scan pivotAgreementCheck 25280 80 = true := by
  decide +kernel

private theorem agreementGroup026_leaf05 : FlatLead.scan pivotAgreementCheck 25360 80 = true := by
  decide +kernel

private theorem agreementGroup026_leaf06 : FlatLead.scan pivotAgreementCheck 25440 80 = true := by
  decide +kernel

private theorem agreementGroup026_leaf07 : FlatLead.scan pivotAgreementCheck 25520 80 = true := by
  decide +kernel

private theorem agreementGroup026_leaf08 : FlatLead.scan pivotAgreementCheck 25600 80 = true := by
  decide +kernel

private theorem agreementGroup026_leaf09 : FlatLead.scan pivotAgreementCheck 25680 80 = true := by
  decide +kernel

private theorem agreementGroup026_leaf10 : FlatLead.scan pivotAgreementCheck 25760 80 = true := by
  decide +kernel

private theorem agreementGroup026_leaf11 : FlatLead.scan pivotAgreementCheck 25840 80 = true := by
  decide +kernel

theorem agreementGroup026 : FlatLead.scan pivotAgreementCheck 24960 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24960) (left := 80) (right := 160)
    agreementGroup026_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25040) (left := 80) (right := 80)
    agreementGroup026_leaf01 agreementGroup026_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25200) (left := 80) (right := 160)
    agreementGroup026_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25280) (left := 80) (right := 80)
    agreementGroup026_leaf04 agreementGroup026_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25440) (left := 80) (right := 160)
    agreementGroup026_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25520) (left := 80) (right := 80)
    agreementGroup026_leaf07 agreementGroup026_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25680) (left := 80) (right := 160)
    agreementGroup026_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25760) (left := 80) (right := 80)
    agreementGroup026_leaf10 agreementGroup026_leaf11))))

end Elkies28.FinalProof
