import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup027_leaf00 : FlatLead.scan pivotAgreementCheck 25920 80 = true := by
  decide +kernel

private theorem agreementGroup027_leaf01 : FlatLead.scan pivotAgreementCheck 26000 80 = true := by
  decide +kernel

private theorem agreementGroup027_leaf02 : FlatLead.scan pivotAgreementCheck 26080 80 = true := by
  decide +kernel

private theorem agreementGroup027_leaf03 : FlatLead.scan pivotAgreementCheck 26160 80 = true := by
  decide +kernel

private theorem agreementGroup027_leaf04 : FlatLead.scan pivotAgreementCheck 26240 80 = true := by
  decide +kernel

private theorem agreementGroup027_leaf05 : FlatLead.scan pivotAgreementCheck 26320 80 = true := by
  decide +kernel

private theorem agreementGroup027_leaf06 : FlatLead.scan pivotAgreementCheck 26400 80 = true := by
  decide +kernel

private theorem agreementGroup027_leaf07 : FlatLead.scan pivotAgreementCheck 26480 80 = true := by
  decide +kernel

private theorem agreementGroup027_leaf08 : FlatLead.scan pivotAgreementCheck 26560 80 = true := by
  decide +kernel

private theorem agreementGroup027_leaf09 : FlatLead.scan pivotAgreementCheck 26640 80 = true := by
  decide +kernel

private theorem agreementGroup027_leaf10 : FlatLead.scan pivotAgreementCheck 26720 80 = true := by
  decide +kernel

private theorem agreementGroup027_leaf11 : FlatLead.scan pivotAgreementCheck 26800 80 = true := by
  decide +kernel

theorem agreementGroup027 : FlatLead.scan pivotAgreementCheck 25920 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25920) (left := 80) (right := 160)
    agreementGroup027_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26000) (left := 80) (right := 80)
    agreementGroup027_leaf01 agreementGroup027_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26160) (left := 80) (right := 160)
    agreementGroup027_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26240) (left := 80) (right := 80)
    agreementGroup027_leaf04 agreementGroup027_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26400) (left := 80) (right := 160)
    agreementGroup027_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26480) (left := 80) (right := 80)
    agreementGroup027_leaf07 agreementGroup027_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26640) (left := 80) (right := 160)
    agreementGroup027_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26720) (left := 80) (right := 80)
    agreementGroup027_leaf10 agreementGroup027_leaf11))))

end Elkies28.FinalProof
