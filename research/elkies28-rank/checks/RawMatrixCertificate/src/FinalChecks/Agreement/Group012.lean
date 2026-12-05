import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup012_leaf00 : FlatLead.scan pivotAgreementCheck 11520 80 = true := by
  decide +kernel

private theorem agreementGroup012_leaf01 : FlatLead.scan pivotAgreementCheck 11600 80 = true := by
  decide +kernel

private theorem agreementGroup012_leaf02 : FlatLead.scan pivotAgreementCheck 11680 80 = true := by
  decide +kernel

private theorem agreementGroup012_leaf03 : FlatLead.scan pivotAgreementCheck 11760 80 = true := by
  decide +kernel

private theorem agreementGroup012_leaf04 : FlatLead.scan pivotAgreementCheck 11840 80 = true := by
  decide +kernel

private theorem agreementGroup012_leaf05 : FlatLead.scan pivotAgreementCheck 11920 80 = true := by
  decide +kernel

private theorem agreementGroup012_leaf06 : FlatLead.scan pivotAgreementCheck 12000 80 = true := by
  decide +kernel

private theorem agreementGroup012_leaf07 : FlatLead.scan pivotAgreementCheck 12080 80 = true := by
  decide +kernel

private theorem agreementGroup012_leaf08 : FlatLead.scan pivotAgreementCheck 12160 80 = true := by
  decide +kernel

private theorem agreementGroup012_leaf09 : FlatLead.scan pivotAgreementCheck 12240 80 = true := by
  decide +kernel

private theorem agreementGroup012_leaf10 : FlatLead.scan pivotAgreementCheck 12320 80 = true := by
  decide +kernel

private theorem agreementGroup012_leaf11 : FlatLead.scan pivotAgreementCheck 12400 80 = true := by
  decide +kernel

theorem agreementGroup012 : FlatLead.scan pivotAgreementCheck 11520 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11520) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11520) (left := 80) (right := 160)
    agreementGroup012_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11600) (left := 80) (right := 80)
    agreementGroup012_leaf01 agreementGroup012_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11760) (left := 80) (right := 160)
    agreementGroup012_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11840) (left := 80) (right := 80)
    agreementGroup012_leaf04 agreementGroup012_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12000) (left := 80) (right := 160)
    agreementGroup012_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12080) (left := 80) (right := 80)
    agreementGroup012_leaf07 agreementGroup012_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12240) (left := 80) (right := 160)
    agreementGroup012_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12320) (left := 80) (right := 80)
    agreementGroup012_leaf10 agreementGroup012_leaf11))))

end Elkies28.FinalProof
