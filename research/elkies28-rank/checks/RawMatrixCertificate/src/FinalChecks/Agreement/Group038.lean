import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup038_leaf00 : FlatLead.scan pivotAgreementCheck 36480 80 = true := by
  decide +kernel

private theorem agreementGroup038_leaf01 : FlatLead.scan pivotAgreementCheck 36560 80 = true := by
  decide +kernel

private theorem agreementGroup038_leaf02 : FlatLead.scan pivotAgreementCheck 36640 80 = true := by
  decide +kernel

private theorem agreementGroup038_leaf03 : FlatLead.scan pivotAgreementCheck 36720 80 = true := by
  decide +kernel

private theorem agreementGroup038_leaf04 : FlatLead.scan pivotAgreementCheck 36800 80 = true := by
  decide +kernel

private theorem agreementGroup038_leaf05 : FlatLead.scan pivotAgreementCheck 36880 80 = true := by
  decide +kernel

private theorem agreementGroup038_leaf06 : FlatLead.scan pivotAgreementCheck 36960 80 = true := by
  decide +kernel

private theorem agreementGroup038_leaf07 : FlatLead.scan pivotAgreementCheck 37040 80 = true := by
  decide +kernel

private theorem agreementGroup038_leaf08 : FlatLead.scan pivotAgreementCheck 37120 80 = true := by
  decide +kernel

private theorem agreementGroup038_leaf09 : FlatLead.scan pivotAgreementCheck 37200 80 = true := by
  decide +kernel

private theorem agreementGroup038_leaf10 : FlatLead.scan pivotAgreementCheck 37280 80 = true := by
  decide +kernel

private theorem agreementGroup038_leaf11 : FlatLead.scan pivotAgreementCheck 37360 80 = true := by
  decide +kernel

theorem agreementGroup038 : FlatLead.scan pivotAgreementCheck 36480 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36480) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36480) (left := 80) (right := 160)
    agreementGroup038_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36560) (left := 80) (right := 80)
    agreementGroup038_leaf01 agreementGroup038_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36720) (left := 80) (right := 160)
    agreementGroup038_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36800) (left := 80) (right := 80)
    agreementGroup038_leaf04 agreementGroup038_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36960) (left := 80) (right := 160)
    agreementGroup038_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 37040) (left := 80) (right := 80)
    agreementGroup038_leaf07 agreementGroup038_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 37200) (left := 80) (right := 160)
    agreementGroup038_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 37280) (left := 80) (right := 80)
    agreementGroup038_leaf10 agreementGroup038_leaf11))))

end Elkies28.FinalProof
