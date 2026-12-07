import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup047_leaf00 : FlatLead.scan pivotAgreementCheck 45120 80 = true := by
  decide +kernel

private theorem agreementGroup047_leaf01 : FlatLead.scan pivotAgreementCheck 45200 80 = true := by
  decide +kernel

private theorem agreementGroup047_leaf02 : FlatLead.scan pivotAgreementCheck 45280 80 = true := by
  decide +kernel

private theorem agreementGroup047_leaf03 : FlatLead.scan pivotAgreementCheck 45360 80 = true := by
  decide +kernel

private theorem agreementGroup047_leaf04 : FlatLead.scan pivotAgreementCheck 45440 80 = true := by
  decide +kernel

private theorem agreementGroup047_leaf05 : FlatLead.scan pivotAgreementCheck 45520 80 = true := by
  decide +kernel

private theorem agreementGroup047_leaf06 : FlatLead.scan pivotAgreementCheck 45600 80 = true := by
  decide +kernel

private theorem agreementGroup047_leaf07 : FlatLead.scan pivotAgreementCheck 45680 80 = true := by
  decide +kernel

private theorem agreementGroup047_leaf08 : FlatLead.scan pivotAgreementCheck 45760 80 = true := by
  decide +kernel

private theorem agreementGroup047_leaf09 : FlatLead.scan pivotAgreementCheck 45840 80 = true := by
  decide +kernel

private theorem agreementGroup047_leaf10 : FlatLead.scan pivotAgreementCheck 45920 80 = true := by
  decide +kernel

private theorem agreementGroup047_leaf11 : FlatLead.scan pivotAgreementCheck 46000 80 = true := by
  decide +kernel

theorem agreementGroup047 : FlatLead.scan pivotAgreementCheck 45120 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 45120) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 45120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 45120) (left := 80) (right := 160)
    agreementGroup047_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 45200) (left := 80) (right := 80)
    agreementGroup047_leaf01 agreementGroup047_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 45360) (left := 80) (right := 160)
    agreementGroup047_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 45440) (left := 80) (right := 80)
    agreementGroup047_leaf04 agreementGroup047_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 45600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 45600) (left := 80) (right := 160)
    agreementGroup047_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 45680) (left := 80) (right := 80)
    agreementGroup047_leaf07 agreementGroup047_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 45840) (left := 80) (right := 160)
    agreementGroup047_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 45920) (left := 80) (right := 80)
    agreementGroup047_leaf10 agreementGroup047_leaf11))))

end Elkies28.FinalProof
