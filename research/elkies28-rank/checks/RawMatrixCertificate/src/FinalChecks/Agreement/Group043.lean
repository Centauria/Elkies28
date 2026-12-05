import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup043_leaf00 : FlatLead.scan pivotAgreementCheck 41280 80 = true := by
  decide +kernel

private theorem agreementGroup043_leaf01 : FlatLead.scan pivotAgreementCheck 41360 80 = true := by
  decide +kernel

private theorem agreementGroup043_leaf02 : FlatLead.scan pivotAgreementCheck 41440 80 = true := by
  decide +kernel

private theorem agreementGroup043_leaf03 : FlatLead.scan pivotAgreementCheck 41520 80 = true := by
  decide +kernel

private theorem agreementGroup043_leaf04 : FlatLead.scan pivotAgreementCheck 41600 80 = true := by
  decide +kernel

private theorem agreementGroup043_leaf05 : FlatLead.scan pivotAgreementCheck 41680 80 = true := by
  decide +kernel

private theorem agreementGroup043_leaf06 : FlatLead.scan pivotAgreementCheck 41760 80 = true := by
  decide +kernel

private theorem agreementGroup043_leaf07 : FlatLead.scan pivotAgreementCheck 41840 80 = true := by
  decide +kernel

private theorem agreementGroup043_leaf08 : FlatLead.scan pivotAgreementCheck 41920 80 = true := by
  decide +kernel

private theorem agreementGroup043_leaf09 : FlatLead.scan pivotAgreementCheck 42000 80 = true := by
  decide +kernel

private theorem agreementGroup043_leaf10 : FlatLead.scan pivotAgreementCheck 42080 80 = true := by
  decide +kernel

private theorem agreementGroup043_leaf11 : FlatLead.scan pivotAgreementCheck 42160 80 = true := by
  decide +kernel

theorem agreementGroup043 : FlatLead.scan pivotAgreementCheck 41280 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41280) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41280) (left := 80) (right := 160)
    agreementGroup043_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41360) (left := 80) (right := 80)
    agreementGroup043_leaf01 agreementGroup043_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41520) (left := 80) (right := 160)
    agreementGroup043_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41600) (left := 80) (right := 80)
    agreementGroup043_leaf04 agreementGroup043_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41760) (left := 80) (right := 160)
    agreementGroup043_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41840) (left := 80) (right := 80)
    agreementGroup043_leaf07 agreementGroup043_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42000) (left := 80) (right := 160)
    agreementGroup043_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42080) (left := 80) (right := 80)
    agreementGroup043_leaf10 agreementGroup043_leaf11))))

end Elkies28.FinalProof
