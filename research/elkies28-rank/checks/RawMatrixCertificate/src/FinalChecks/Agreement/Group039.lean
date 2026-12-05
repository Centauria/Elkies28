import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup039_leaf00 : FlatLead.scan pivotAgreementCheck 37440 80 = true := by
  decide +kernel

private theorem agreementGroup039_leaf01 : FlatLead.scan pivotAgreementCheck 37520 80 = true := by
  decide +kernel

private theorem agreementGroup039_leaf02 : FlatLead.scan pivotAgreementCheck 37600 80 = true := by
  decide +kernel

private theorem agreementGroup039_leaf03 : FlatLead.scan pivotAgreementCheck 37680 80 = true := by
  decide +kernel

private theorem agreementGroup039_leaf04 : FlatLead.scan pivotAgreementCheck 37760 80 = true := by
  decide +kernel

private theorem agreementGroup039_leaf05 : FlatLead.scan pivotAgreementCheck 37840 80 = true := by
  decide +kernel

private theorem agreementGroup039_leaf06 : FlatLead.scan pivotAgreementCheck 37920 80 = true := by
  decide +kernel

private theorem agreementGroup039_leaf07 : FlatLead.scan pivotAgreementCheck 38000 80 = true := by
  decide +kernel

private theorem agreementGroup039_leaf08 : FlatLead.scan pivotAgreementCheck 38080 80 = true := by
  decide +kernel

private theorem agreementGroup039_leaf09 : FlatLead.scan pivotAgreementCheck 38160 80 = true := by
  decide +kernel

private theorem agreementGroup039_leaf10 : FlatLead.scan pivotAgreementCheck 38240 80 = true := by
  decide +kernel

private theorem agreementGroup039_leaf11 : FlatLead.scan pivotAgreementCheck 38320 80 = true := by
  decide +kernel

theorem agreementGroup039 : FlatLead.scan pivotAgreementCheck 37440 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 37440) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 37440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 37440) (left := 80) (right := 160)
    agreementGroup039_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 37520) (left := 80) (right := 80)
    agreementGroup039_leaf01 agreementGroup039_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 37680) (left := 80) (right := 160)
    agreementGroup039_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 37760) (left := 80) (right := 80)
    agreementGroup039_leaf04 agreementGroup039_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 37920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 37920) (left := 80) (right := 160)
    agreementGroup039_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38000) (left := 80) (right := 80)
    agreementGroup039_leaf07 agreementGroup039_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38160) (left := 80) (right := 160)
    agreementGroup039_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38240) (left := 80) (right := 80)
    agreementGroup039_leaf10 agreementGroup039_leaf11))))

end Elkies28.FinalProof
