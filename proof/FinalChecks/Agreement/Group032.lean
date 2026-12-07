import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup032_leaf00 : FlatLead.scan pivotAgreementCheck 30720 80 = true := by
  decide +kernel

private theorem agreementGroup032_leaf01 : FlatLead.scan pivotAgreementCheck 30800 80 = true := by
  decide +kernel

private theorem agreementGroup032_leaf02 : FlatLead.scan pivotAgreementCheck 30880 80 = true := by
  decide +kernel

private theorem agreementGroup032_leaf03 : FlatLead.scan pivotAgreementCheck 30960 80 = true := by
  decide +kernel

private theorem agreementGroup032_leaf04 : FlatLead.scan pivotAgreementCheck 31040 80 = true := by
  decide +kernel

private theorem agreementGroup032_leaf05 : FlatLead.scan pivotAgreementCheck 31120 80 = true := by
  decide +kernel

private theorem agreementGroup032_leaf06 : FlatLead.scan pivotAgreementCheck 31200 80 = true := by
  decide +kernel

private theorem agreementGroup032_leaf07 : FlatLead.scan pivotAgreementCheck 31280 80 = true := by
  decide +kernel

private theorem agreementGroup032_leaf08 : FlatLead.scan pivotAgreementCheck 31360 80 = true := by
  decide +kernel

private theorem agreementGroup032_leaf09 : FlatLead.scan pivotAgreementCheck 31440 80 = true := by
  decide +kernel

private theorem agreementGroup032_leaf10 : FlatLead.scan pivotAgreementCheck 31520 80 = true := by
  decide +kernel

private theorem agreementGroup032_leaf11 : FlatLead.scan pivotAgreementCheck 31600 80 = true := by
  decide +kernel

theorem agreementGroup032 : FlatLead.scan pivotAgreementCheck 30720 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30720) (left := 80) (right := 160)
    agreementGroup032_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30800) (left := 80) (right := 80)
    agreementGroup032_leaf01 agreementGroup032_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30960) (left := 80) (right := 160)
    agreementGroup032_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 31040) (left := 80) (right := 80)
    agreementGroup032_leaf04 agreementGroup032_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 31200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 31200) (left := 80) (right := 160)
    agreementGroup032_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 31280) (left := 80) (right := 80)
    agreementGroup032_leaf07 agreementGroup032_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 31440) (left := 80) (right := 160)
    agreementGroup032_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 31520) (left := 80) (right := 80)
    agreementGroup032_leaf10 agreementGroup032_leaf11))))

end Elkies28.FinalProof
