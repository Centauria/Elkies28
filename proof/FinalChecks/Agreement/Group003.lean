import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup003_leaf00 : FlatLead.scan pivotAgreementCheck 2880 80 = true := by
  decide +kernel

private theorem agreementGroup003_leaf01 : FlatLead.scan pivotAgreementCheck 2960 80 = true := by
  decide +kernel

private theorem agreementGroup003_leaf02 : FlatLead.scan pivotAgreementCheck 3040 80 = true := by
  decide +kernel

private theorem agreementGroup003_leaf03 : FlatLead.scan pivotAgreementCheck 3120 80 = true := by
  decide +kernel

private theorem agreementGroup003_leaf04 : FlatLead.scan pivotAgreementCheck 3200 80 = true := by
  decide +kernel

private theorem agreementGroup003_leaf05 : FlatLead.scan pivotAgreementCheck 3280 80 = true := by
  decide +kernel

private theorem agreementGroup003_leaf06 : FlatLead.scan pivotAgreementCheck 3360 80 = true := by
  decide +kernel

private theorem agreementGroup003_leaf07 : FlatLead.scan pivotAgreementCheck 3440 80 = true := by
  decide +kernel

private theorem agreementGroup003_leaf08 : FlatLead.scan pivotAgreementCheck 3520 80 = true := by
  decide +kernel

private theorem agreementGroup003_leaf09 : FlatLead.scan pivotAgreementCheck 3600 80 = true := by
  decide +kernel

private theorem agreementGroup003_leaf10 : FlatLead.scan pivotAgreementCheck 3680 80 = true := by
  decide +kernel

private theorem agreementGroup003_leaf11 : FlatLead.scan pivotAgreementCheck 3760 80 = true := by
  decide +kernel

theorem agreementGroup003 : FlatLead.scan pivotAgreementCheck 2880 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2880) (left := 80) (right := 160)
    agreementGroup003_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2960) (left := 80) (right := 80)
    agreementGroup003_leaf01 agreementGroup003_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 3120) (left := 80) (right := 160)
    agreementGroup003_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 3200) (left := 80) (right := 80)
    agreementGroup003_leaf04 agreementGroup003_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 3360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 3360) (left := 80) (right := 160)
    agreementGroup003_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 3440) (left := 80) (right := 80)
    agreementGroup003_leaf07 agreementGroup003_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 3600) (left := 80) (right := 160)
    agreementGroup003_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 3680) (left := 80) (right := 80)
    agreementGroup003_leaf10 agreementGroup003_leaf11))))

end Elkies28.FinalProof
