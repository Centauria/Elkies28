import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup079_leaf00 : FlatLead.scan pivotAgreementCheck 75840 80 = true := by
  decide +kernel

private theorem agreementGroup079_leaf01 : FlatLead.scan pivotAgreementCheck 75920 80 = true := by
  decide +kernel

private theorem agreementGroup079_leaf02 : FlatLead.scan pivotAgreementCheck 76000 80 = true := by
  decide +kernel

private theorem agreementGroup079_leaf03 : FlatLead.scan pivotAgreementCheck 76080 80 = true := by
  decide +kernel

private theorem agreementGroup079_leaf04 : FlatLead.scan pivotAgreementCheck 76160 80 = true := by
  decide +kernel

private theorem agreementGroup079_leaf05 : FlatLead.scan pivotAgreementCheck 76240 80 = true := by
  decide +kernel

private theorem agreementGroup079_leaf06 : FlatLead.scan pivotAgreementCheck 76320 80 = true := by
  decide +kernel

private theorem agreementGroup079_leaf07 : FlatLead.scan pivotAgreementCheck 76400 80 = true := by
  decide +kernel

private theorem agreementGroup079_leaf08 : FlatLead.scan pivotAgreementCheck 76480 80 = true := by
  decide +kernel

private theorem agreementGroup079_leaf09 : FlatLead.scan pivotAgreementCheck 76560 80 = true := by
  decide +kernel

private theorem agreementGroup079_leaf10 : FlatLead.scan pivotAgreementCheck 76640 80 = true := by
  decide +kernel

private theorem agreementGroup079_leaf11 : FlatLead.scan pivotAgreementCheck 76720 80 = true := by
  decide +kernel

theorem agreementGroup079 : FlatLead.scan pivotAgreementCheck 75840 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75840) (left := 80) (right := 160)
    agreementGroup079_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75920) (left := 80) (right := 80)
    agreementGroup079_leaf01 agreementGroup079_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 76080) (left := 80) (right := 160)
    agreementGroup079_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 76160) (left := 80) (right := 80)
    agreementGroup079_leaf04 agreementGroup079_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 76320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 76320) (left := 80) (right := 160)
    agreementGroup079_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 76400) (left := 80) (right := 80)
    agreementGroup079_leaf07 agreementGroup079_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 76560) (left := 80) (right := 160)
    agreementGroup079_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 76640) (left := 80) (right := 80)
    agreementGroup079_leaf10 agreementGroup079_leaf11))))

end Elkies28.FinalProof
