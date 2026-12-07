import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup075_leaf00 : FlatLead.scan pivotAgreementCheck 72000 80 = true := by
  decide +kernel

private theorem agreementGroup075_leaf01 : FlatLead.scan pivotAgreementCheck 72080 80 = true := by
  decide +kernel

private theorem agreementGroup075_leaf02 : FlatLead.scan pivotAgreementCheck 72160 80 = true := by
  decide +kernel

private theorem agreementGroup075_leaf03 : FlatLead.scan pivotAgreementCheck 72240 80 = true := by
  decide +kernel

private theorem agreementGroup075_leaf04 : FlatLead.scan pivotAgreementCheck 72320 80 = true := by
  decide +kernel

private theorem agreementGroup075_leaf05 : FlatLead.scan pivotAgreementCheck 72400 80 = true := by
  decide +kernel

private theorem agreementGroup075_leaf06 : FlatLead.scan pivotAgreementCheck 72480 80 = true := by
  decide +kernel

private theorem agreementGroup075_leaf07 : FlatLead.scan pivotAgreementCheck 72560 80 = true := by
  decide +kernel

private theorem agreementGroup075_leaf08 : FlatLead.scan pivotAgreementCheck 72640 80 = true := by
  decide +kernel

private theorem agreementGroup075_leaf09 : FlatLead.scan pivotAgreementCheck 72720 80 = true := by
  decide +kernel

private theorem agreementGroup075_leaf10 : FlatLead.scan pivotAgreementCheck 72800 80 = true := by
  decide +kernel

private theorem agreementGroup075_leaf11 : FlatLead.scan pivotAgreementCheck 72880 80 = true := by
  decide +kernel

theorem agreementGroup075 : FlatLead.scan pivotAgreementCheck 72000 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72000) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72000) (left := 80) (right := 160)
    agreementGroup075_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72080) (left := 80) (right := 80)
    agreementGroup075_leaf01 agreementGroup075_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72240) (left := 80) (right := 160)
    agreementGroup075_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72320) (left := 80) (right := 80)
    agreementGroup075_leaf04 agreementGroup075_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72480) (left := 80) (right := 160)
    agreementGroup075_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72560) (left := 80) (right := 80)
    agreementGroup075_leaf07 agreementGroup075_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72720) (left := 80) (right := 160)
    agreementGroup075_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72800) (left := 80) (right := 80)
    agreementGroup075_leaf10 agreementGroup075_leaf11))))

end Elkies28.FinalProof
