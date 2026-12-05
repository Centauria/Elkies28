import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup009_leaf00 : FlatLead.scan pivotAgreementCheck 8640 80 = true := by
  decide +kernel

private theorem agreementGroup009_leaf01 : FlatLead.scan pivotAgreementCheck 8720 80 = true := by
  decide +kernel

private theorem agreementGroup009_leaf02 : FlatLead.scan pivotAgreementCheck 8800 80 = true := by
  decide +kernel

private theorem agreementGroup009_leaf03 : FlatLead.scan pivotAgreementCheck 8880 80 = true := by
  decide +kernel

private theorem agreementGroup009_leaf04 : FlatLead.scan pivotAgreementCheck 8960 80 = true := by
  decide +kernel

private theorem agreementGroup009_leaf05 : FlatLead.scan pivotAgreementCheck 9040 80 = true := by
  decide +kernel

private theorem agreementGroup009_leaf06 : FlatLead.scan pivotAgreementCheck 9120 80 = true := by
  decide +kernel

private theorem agreementGroup009_leaf07 : FlatLead.scan pivotAgreementCheck 9200 80 = true := by
  decide +kernel

private theorem agreementGroup009_leaf08 : FlatLead.scan pivotAgreementCheck 9280 80 = true := by
  decide +kernel

private theorem agreementGroup009_leaf09 : FlatLead.scan pivotAgreementCheck 9360 80 = true := by
  decide +kernel

private theorem agreementGroup009_leaf10 : FlatLead.scan pivotAgreementCheck 9440 80 = true := by
  decide +kernel

private theorem agreementGroup009_leaf11 : FlatLead.scan pivotAgreementCheck 9520 80 = true := by
  decide +kernel

theorem agreementGroup009 : FlatLead.scan pivotAgreementCheck 8640 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8640) (left := 80) (right := 160)
    agreementGroup009_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8720) (left := 80) (right := 80)
    agreementGroup009_leaf01 agreementGroup009_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8880) (left := 80) (right := 160)
    agreementGroup009_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8960) (left := 80) (right := 80)
    agreementGroup009_leaf04 agreementGroup009_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9120) (left := 80) (right := 160)
    agreementGroup009_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9200) (left := 80) (right := 80)
    agreementGroup009_leaf07 agreementGroup009_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9360) (left := 80) (right := 160)
    agreementGroup009_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9440) (left := 80) (right := 80)
    agreementGroup009_leaf10 agreementGroup009_leaf11))))

end Elkies28.FinalProof
