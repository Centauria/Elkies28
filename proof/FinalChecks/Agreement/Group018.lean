import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup018_leaf00 : FlatLead.scan pivotAgreementCheck 17280 80 = true := by
  decide +kernel

private theorem agreementGroup018_leaf01 : FlatLead.scan pivotAgreementCheck 17360 80 = true := by
  decide +kernel

private theorem agreementGroup018_leaf02 : FlatLead.scan pivotAgreementCheck 17440 80 = true := by
  decide +kernel

private theorem agreementGroup018_leaf03 : FlatLead.scan pivotAgreementCheck 17520 80 = true := by
  decide +kernel

private theorem agreementGroup018_leaf04 : FlatLead.scan pivotAgreementCheck 17600 80 = true := by
  decide +kernel

private theorem agreementGroup018_leaf05 : FlatLead.scan pivotAgreementCheck 17680 80 = true := by
  decide +kernel

private theorem agreementGroup018_leaf06 : FlatLead.scan pivotAgreementCheck 17760 80 = true := by
  decide +kernel

private theorem agreementGroup018_leaf07 : FlatLead.scan pivotAgreementCheck 17840 80 = true := by
  decide +kernel

private theorem agreementGroup018_leaf08 : FlatLead.scan pivotAgreementCheck 17920 80 = true := by
  decide +kernel

private theorem agreementGroup018_leaf09 : FlatLead.scan pivotAgreementCheck 18000 80 = true := by
  decide +kernel

private theorem agreementGroup018_leaf10 : FlatLead.scan pivotAgreementCheck 18080 80 = true := by
  decide +kernel

private theorem agreementGroup018_leaf11 : FlatLead.scan pivotAgreementCheck 18160 80 = true := by
  decide +kernel

theorem agreementGroup018 : FlatLead.scan pivotAgreementCheck 17280 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17280) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17280) (left := 80) (right := 160)
    agreementGroup018_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17360) (left := 80) (right := 80)
    agreementGroup018_leaf01 agreementGroup018_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17520) (left := 80) (right := 160)
    agreementGroup018_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17600) (left := 80) (right := 80)
    agreementGroup018_leaf04 agreementGroup018_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17760) (left := 80) (right := 160)
    agreementGroup018_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17840) (left := 80) (right := 80)
    agreementGroup018_leaf07 agreementGroup018_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18000) (left := 80) (right := 160)
    agreementGroup018_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18080) (left := 80) (right := 80)
    agreementGroup018_leaf10 agreementGroup018_leaf11))))

end Elkies28.FinalProof
