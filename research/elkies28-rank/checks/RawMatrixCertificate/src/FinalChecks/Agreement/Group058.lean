import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup058_leaf00 : FlatLead.scan pivotAgreementCheck 55680 80 = true := by
  decide +kernel

private theorem agreementGroup058_leaf01 : FlatLead.scan pivotAgreementCheck 55760 80 = true := by
  decide +kernel

private theorem agreementGroup058_leaf02 : FlatLead.scan pivotAgreementCheck 55840 80 = true := by
  decide +kernel

private theorem agreementGroup058_leaf03 : FlatLead.scan pivotAgreementCheck 55920 80 = true := by
  decide +kernel

private theorem agreementGroup058_leaf04 : FlatLead.scan pivotAgreementCheck 56000 80 = true := by
  decide +kernel

private theorem agreementGroup058_leaf05 : FlatLead.scan pivotAgreementCheck 56080 80 = true := by
  decide +kernel

private theorem agreementGroup058_leaf06 : FlatLead.scan pivotAgreementCheck 56160 80 = true := by
  decide +kernel

private theorem agreementGroup058_leaf07 : FlatLead.scan pivotAgreementCheck 56240 80 = true := by
  decide +kernel

private theorem agreementGroup058_leaf08 : FlatLead.scan pivotAgreementCheck 56320 80 = true := by
  decide +kernel

private theorem agreementGroup058_leaf09 : FlatLead.scan pivotAgreementCheck 56400 80 = true := by
  decide +kernel

private theorem agreementGroup058_leaf10 : FlatLead.scan pivotAgreementCheck 56480 80 = true := by
  decide +kernel

private theorem agreementGroup058_leaf11 : FlatLead.scan pivotAgreementCheck 56560 80 = true := by
  decide +kernel

theorem agreementGroup058 : FlatLead.scan pivotAgreementCheck 55680 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 55680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 55680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 55680) (left := 80) (right := 160)
    agreementGroup058_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 55760) (left := 80) (right := 80)
    agreementGroup058_leaf01 agreementGroup058_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 55920) (left := 80) (right := 160)
    agreementGroup058_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56000) (left := 80) (right := 80)
    agreementGroup058_leaf04 agreementGroup058_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56160) (left := 80) (right := 160)
    agreementGroup058_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56240) (left := 80) (right := 80)
    agreementGroup058_leaf07 agreementGroup058_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56400) (left := 80) (right := 160)
    agreementGroup058_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56480) (left := 80) (right := 80)
    agreementGroup058_leaf10 agreementGroup058_leaf11))))

end Elkies28.FinalProof
