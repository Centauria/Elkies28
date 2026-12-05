import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup065_leaf00 : FlatLead.scan pivotAgreementCheck 62400 80 = true := by
  decide +kernel

private theorem agreementGroup065_leaf01 : FlatLead.scan pivotAgreementCheck 62480 80 = true := by
  decide +kernel

private theorem agreementGroup065_leaf02 : FlatLead.scan pivotAgreementCheck 62560 80 = true := by
  decide +kernel

private theorem agreementGroup065_leaf03 : FlatLead.scan pivotAgreementCheck 62640 80 = true := by
  decide +kernel

private theorem agreementGroup065_leaf04 : FlatLead.scan pivotAgreementCheck 62720 80 = true := by
  decide +kernel

private theorem agreementGroup065_leaf05 : FlatLead.scan pivotAgreementCheck 62800 80 = true := by
  decide +kernel

private theorem agreementGroup065_leaf06 : FlatLead.scan pivotAgreementCheck 62880 80 = true := by
  decide +kernel

private theorem agreementGroup065_leaf07 : FlatLead.scan pivotAgreementCheck 62960 80 = true := by
  decide +kernel

private theorem agreementGroup065_leaf08 : FlatLead.scan pivotAgreementCheck 63040 80 = true := by
  decide +kernel

private theorem agreementGroup065_leaf09 : FlatLead.scan pivotAgreementCheck 63120 80 = true := by
  decide +kernel

private theorem agreementGroup065_leaf10 : FlatLead.scan pivotAgreementCheck 63200 80 = true := by
  decide +kernel

private theorem agreementGroup065_leaf11 : FlatLead.scan pivotAgreementCheck 63280 80 = true := by
  decide +kernel

theorem agreementGroup065 : FlatLead.scan pivotAgreementCheck 62400 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62400) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62400) (left := 80) (right := 160)
    agreementGroup065_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62480) (left := 80) (right := 80)
    agreementGroup065_leaf01 agreementGroup065_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62640) (left := 80) (right := 160)
    agreementGroup065_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62720) (left := 80) (right := 80)
    agreementGroup065_leaf04 agreementGroup065_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62880) (left := 80) (right := 160)
    agreementGroup065_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62960) (left := 80) (right := 80)
    agreementGroup065_leaf07 agreementGroup065_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 63120) (left := 80) (right := 160)
    agreementGroup065_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 63200) (left := 80) (right := 80)
    agreementGroup065_leaf10 agreementGroup065_leaf11))))

end Elkies28.FinalProof
