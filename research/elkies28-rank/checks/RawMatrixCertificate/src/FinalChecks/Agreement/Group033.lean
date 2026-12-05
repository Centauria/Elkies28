import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup033_leaf00 : FlatLead.scan pivotAgreementCheck 31680 80 = true := by
  decide +kernel

private theorem agreementGroup033_leaf01 : FlatLead.scan pivotAgreementCheck 31760 80 = true := by
  decide +kernel

private theorem agreementGroup033_leaf02 : FlatLead.scan pivotAgreementCheck 31840 80 = true := by
  decide +kernel

private theorem agreementGroup033_leaf03 : FlatLead.scan pivotAgreementCheck 31920 80 = true := by
  decide +kernel

private theorem agreementGroup033_leaf04 : FlatLead.scan pivotAgreementCheck 32000 80 = true := by
  decide +kernel

private theorem agreementGroup033_leaf05 : FlatLead.scan pivotAgreementCheck 32080 80 = true := by
  decide +kernel

private theorem agreementGroup033_leaf06 : FlatLead.scan pivotAgreementCheck 32160 80 = true := by
  decide +kernel

private theorem agreementGroup033_leaf07 : FlatLead.scan pivotAgreementCheck 32240 80 = true := by
  decide +kernel

private theorem agreementGroup033_leaf08 : FlatLead.scan pivotAgreementCheck 32320 80 = true := by
  decide +kernel

private theorem agreementGroup033_leaf09 : FlatLead.scan pivotAgreementCheck 32400 80 = true := by
  decide +kernel

private theorem agreementGroup033_leaf10 : FlatLead.scan pivotAgreementCheck 32480 80 = true := by
  decide +kernel

private theorem agreementGroup033_leaf11 : FlatLead.scan pivotAgreementCheck 32560 80 = true := by
  decide +kernel

theorem agreementGroup033 : FlatLead.scan pivotAgreementCheck 31680 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 31680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 31680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 31680) (left := 80) (right := 160)
    agreementGroup033_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 31760) (left := 80) (right := 80)
    agreementGroup033_leaf01 agreementGroup033_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 31920) (left := 80) (right := 160)
    agreementGroup033_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32000) (left := 80) (right := 80)
    agreementGroup033_leaf04 agreementGroup033_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32160) (left := 80) (right := 160)
    agreementGroup033_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32240) (left := 80) (right := 80)
    agreementGroup033_leaf07 agreementGroup033_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32400) (left := 80) (right := 160)
    agreementGroup033_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32480) (left := 80) (right := 80)
    agreementGroup033_leaf10 agreementGroup033_leaf11))))

end Elkies28.FinalProof
