import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup059_leaf00 : FlatLead.scan pivotAgreementCheck 56640 80 = true := by
  decide +kernel

private theorem agreementGroup059_leaf01 : FlatLead.scan pivotAgreementCheck 56720 80 = true := by
  decide +kernel

private theorem agreementGroup059_leaf02 : FlatLead.scan pivotAgreementCheck 56800 80 = true := by
  decide +kernel

private theorem agreementGroup059_leaf03 : FlatLead.scan pivotAgreementCheck 56880 80 = true := by
  decide +kernel

private theorem agreementGroup059_leaf04 : FlatLead.scan pivotAgreementCheck 56960 80 = true := by
  decide +kernel

private theorem agreementGroup059_leaf05 : FlatLead.scan pivotAgreementCheck 57040 80 = true := by
  decide +kernel

private theorem agreementGroup059_leaf06 : FlatLead.scan pivotAgreementCheck 57120 80 = true := by
  decide +kernel

private theorem agreementGroup059_leaf07 : FlatLead.scan pivotAgreementCheck 57200 80 = true := by
  decide +kernel

private theorem agreementGroup059_leaf08 : FlatLead.scan pivotAgreementCheck 57280 80 = true := by
  decide +kernel

private theorem agreementGroup059_leaf09 : FlatLead.scan pivotAgreementCheck 57360 80 = true := by
  decide +kernel

private theorem agreementGroup059_leaf10 : FlatLead.scan pivotAgreementCheck 57440 80 = true := by
  decide +kernel

private theorem agreementGroup059_leaf11 : FlatLead.scan pivotAgreementCheck 57520 80 = true := by
  decide +kernel

theorem agreementGroup059 : FlatLead.scan pivotAgreementCheck 56640 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56640) (left := 80) (right := 160)
    agreementGroup059_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56720) (left := 80) (right := 80)
    agreementGroup059_leaf01 agreementGroup059_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56880) (left := 80) (right := 160)
    agreementGroup059_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56960) (left := 80) (right := 80)
    agreementGroup059_leaf04 agreementGroup059_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57120) (left := 80) (right := 160)
    agreementGroup059_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57200) (left := 80) (right := 80)
    agreementGroup059_leaf07 agreementGroup059_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57360) (left := 80) (right := 160)
    agreementGroup059_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57440) (left := 80) (right := 80)
    agreementGroup059_leaf10 agreementGroup059_leaf11))))

end Elkies28.FinalProof
