import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup052_leaf00 : FlatLead.scan pivotAgreementCheck 49920 80 = true := by
  decide +kernel

private theorem agreementGroup052_leaf01 : FlatLead.scan pivotAgreementCheck 50000 80 = true := by
  decide +kernel

private theorem agreementGroup052_leaf02 : FlatLead.scan pivotAgreementCheck 50080 80 = true := by
  decide +kernel

private theorem agreementGroup052_leaf03 : FlatLead.scan pivotAgreementCheck 50160 80 = true := by
  decide +kernel

private theorem agreementGroup052_leaf04 : FlatLead.scan pivotAgreementCheck 50240 80 = true := by
  decide +kernel

private theorem agreementGroup052_leaf05 : FlatLead.scan pivotAgreementCheck 50320 80 = true := by
  decide +kernel

private theorem agreementGroup052_leaf06 : FlatLead.scan pivotAgreementCheck 50400 80 = true := by
  decide +kernel

private theorem agreementGroup052_leaf07 : FlatLead.scan pivotAgreementCheck 50480 80 = true := by
  decide +kernel

private theorem agreementGroup052_leaf08 : FlatLead.scan pivotAgreementCheck 50560 80 = true := by
  decide +kernel

private theorem agreementGroup052_leaf09 : FlatLead.scan pivotAgreementCheck 50640 80 = true := by
  decide +kernel

private theorem agreementGroup052_leaf10 : FlatLead.scan pivotAgreementCheck 50720 80 = true := by
  decide +kernel

private theorem agreementGroup052_leaf11 : FlatLead.scan pivotAgreementCheck 50800 80 = true := by
  decide +kernel

theorem agreementGroup052 : FlatLead.scan pivotAgreementCheck 49920 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49920) (left := 80) (right := 160)
    agreementGroup052_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50000) (left := 80) (right := 80)
    agreementGroup052_leaf01 agreementGroup052_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50160) (left := 80) (right := 160)
    agreementGroup052_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50240) (left := 80) (right := 80)
    agreementGroup052_leaf04 agreementGroup052_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50400) (left := 80) (right := 160)
    agreementGroup052_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50480) (left := 80) (right := 80)
    agreementGroup052_leaf07 agreementGroup052_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50640) (left := 80) (right := 160)
    agreementGroup052_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50720) (left := 80) (right := 80)
    agreementGroup052_leaf10 agreementGroup052_leaf11))))

end Elkies28.FinalProof
