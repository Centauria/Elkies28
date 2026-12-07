import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup034_leaf00 : FlatLead.scan pivotAgreementCheck 32640 80 = true := by
  decide +kernel

private theorem agreementGroup034_leaf01 : FlatLead.scan pivotAgreementCheck 32720 80 = true := by
  decide +kernel

private theorem agreementGroup034_leaf02 : FlatLead.scan pivotAgreementCheck 32800 80 = true := by
  decide +kernel

private theorem agreementGroup034_leaf03 : FlatLead.scan pivotAgreementCheck 32880 80 = true := by
  decide +kernel

private theorem agreementGroup034_leaf04 : FlatLead.scan pivotAgreementCheck 32960 80 = true := by
  decide +kernel

private theorem agreementGroup034_leaf05 : FlatLead.scan pivotAgreementCheck 33040 80 = true := by
  decide +kernel

private theorem agreementGroup034_leaf06 : FlatLead.scan pivotAgreementCheck 33120 80 = true := by
  decide +kernel

private theorem agreementGroup034_leaf07 : FlatLead.scan pivotAgreementCheck 33200 80 = true := by
  decide +kernel

private theorem agreementGroup034_leaf08 : FlatLead.scan pivotAgreementCheck 33280 80 = true := by
  decide +kernel

private theorem agreementGroup034_leaf09 : FlatLead.scan pivotAgreementCheck 33360 80 = true := by
  decide +kernel

private theorem agreementGroup034_leaf10 : FlatLead.scan pivotAgreementCheck 33440 80 = true := by
  decide +kernel

private theorem agreementGroup034_leaf11 : FlatLead.scan pivotAgreementCheck 33520 80 = true := by
  decide +kernel

theorem agreementGroup034 : FlatLead.scan pivotAgreementCheck 32640 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32640) (left := 80) (right := 160)
    agreementGroup034_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32720) (left := 80) (right := 80)
    agreementGroup034_leaf01 agreementGroup034_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32880) (left := 80) (right := 160)
    agreementGroup034_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32960) (left := 80) (right := 80)
    agreementGroup034_leaf04 agreementGroup034_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33120) (left := 80) (right := 160)
    agreementGroup034_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33200) (left := 80) (right := 80)
    agreementGroup034_leaf07 agreementGroup034_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33360) (left := 80) (right := 160)
    agreementGroup034_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33440) (left := 80) (right := 80)
    agreementGroup034_leaf10 agreementGroup034_leaf11))))

end Elkies28.FinalProof
