import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup055_leaf00 : FlatLead.scan pivotAgreementCheck 52800 80 = true := by
  decide +kernel

private theorem agreementGroup055_leaf01 : FlatLead.scan pivotAgreementCheck 52880 80 = true := by
  decide +kernel

private theorem agreementGroup055_leaf02 : FlatLead.scan pivotAgreementCheck 52960 80 = true := by
  decide +kernel

private theorem agreementGroup055_leaf03 : FlatLead.scan pivotAgreementCheck 53040 80 = true := by
  decide +kernel

private theorem agreementGroup055_leaf04 : FlatLead.scan pivotAgreementCheck 53120 80 = true := by
  decide +kernel

private theorem agreementGroup055_leaf05 : FlatLead.scan pivotAgreementCheck 53200 80 = true := by
  decide +kernel

private theorem agreementGroup055_leaf06 : FlatLead.scan pivotAgreementCheck 53280 80 = true := by
  decide +kernel

private theorem agreementGroup055_leaf07 : FlatLead.scan pivotAgreementCheck 53360 80 = true := by
  decide +kernel

private theorem agreementGroup055_leaf08 : FlatLead.scan pivotAgreementCheck 53440 80 = true := by
  decide +kernel

private theorem agreementGroup055_leaf09 : FlatLead.scan pivotAgreementCheck 53520 80 = true := by
  decide +kernel

private theorem agreementGroup055_leaf10 : FlatLead.scan pivotAgreementCheck 53600 80 = true := by
  decide +kernel

private theorem agreementGroup055_leaf11 : FlatLead.scan pivotAgreementCheck 53680 80 = true := by
  decide +kernel

theorem agreementGroup055 : FlatLead.scan pivotAgreementCheck 52800 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 52800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 52800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 52800) (left := 80) (right := 160)
    agreementGroup055_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 52880) (left := 80) (right := 80)
    agreementGroup055_leaf01 agreementGroup055_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53040) (left := 80) (right := 160)
    agreementGroup055_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53120) (left := 80) (right := 80)
    agreementGroup055_leaf04 agreementGroup055_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53280) (left := 80) (right := 160)
    agreementGroup055_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53360) (left := 80) (right := 80)
    agreementGroup055_leaf07 agreementGroup055_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53520) (left := 80) (right := 160)
    agreementGroup055_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53600) (left := 80) (right := 80)
    agreementGroup055_leaf10 agreementGroup055_leaf11))))

end Elkies28.FinalProof
