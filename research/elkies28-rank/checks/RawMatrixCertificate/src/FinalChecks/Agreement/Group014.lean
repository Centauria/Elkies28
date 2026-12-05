import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup014_leaf00 : FlatLead.scan pivotAgreementCheck 13440 80 = true := by
  decide +kernel

private theorem agreementGroup014_leaf01 : FlatLead.scan pivotAgreementCheck 13520 80 = true := by
  decide +kernel

private theorem agreementGroup014_leaf02 : FlatLead.scan pivotAgreementCheck 13600 80 = true := by
  decide +kernel

private theorem agreementGroup014_leaf03 : FlatLead.scan pivotAgreementCheck 13680 80 = true := by
  decide +kernel

private theorem agreementGroup014_leaf04 : FlatLead.scan pivotAgreementCheck 13760 80 = true := by
  decide +kernel

private theorem agreementGroup014_leaf05 : FlatLead.scan pivotAgreementCheck 13840 80 = true := by
  decide +kernel

private theorem agreementGroup014_leaf06 : FlatLead.scan pivotAgreementCheck 13920 80 = true := by
  decide +kernel

private theorem agreementGroup014_leaf07 : FlatLead.scan pivotAgreementCheck 14000 80 = true := by
  decide +kernel

private theorem agreementGroup014_leaf08 : FlatLead.scan pivotAgreementCheck 14080 80 = true := by
  decide +kernel

private theorem agreementGroup014_leaf09 : FlatLead.scan pivotAgreementCheck 14160 80 = true := by
  decide +kernel

private theorem agreementGroup014_leaf10 : FlatLead.scan pivotAgreementCheck 14240 80 = true := by
  decide +kernel

private theorem agreementGroup014_leaf11 : FlatLead.scan pivotAgreementCheck 14320 80 = true := by
  decide +kernel

theorem agreementGroup014 : FlatLead.scan pivotAgreementCheck 13440 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 13440) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 13440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 13440) (left := 80) (right := 160)
    agreementGroup014_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 13520) (left := 80) (right := 80)
    agreementGroup014_leaf01 agreementGroup014_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 13680) (left := 80) (right := 160)
    agreementGroup014_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 13760) (left := 80) (right := 80)
    agreementGroup014_leaf04 agreementGroup014_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 13920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 13920) (left := 80) (right := 160)
    agreementGroup014_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14000) (left := 80) (right := 80)
    agreementGroup014_leaf07 agreementGroup014_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14160) (left := 80) (right := 160)
    agreementGroup014_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14240) (left := 80) (right := 80)
    agreementGroup014_leaf10 agreementGroup014_leaf11))))

end Elkies28.FinalProof
