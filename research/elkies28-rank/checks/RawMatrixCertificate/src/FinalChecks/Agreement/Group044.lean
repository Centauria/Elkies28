import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup044_leaf00 : FlatLead.scan pivotAgreementCheck 42240 80 = true := by
  decide +kernel

private theorem agreementGroup044_leaf01 : FlatLead.scan pivotAgreementCheck 42320 80 = true := by
  decide +kernel

private theorem agreementGroup044_leaf02 : FlatLead.scan pivotAgreementCheck 42400 80 = true := by
  decide +kernel

private theorem agreementGroup044_leaf03 : FlatLead.scan pivotAgreementCheck 42480 80 = true := by
  decide +kernel

private theorem agreementGroup044_leaf04 : FlatLead.scan pivotAgreementCheck 42560 80 = true := by
  decide +kernel

private theorem agreementGroup044_leaf05 : FlatLead.scan pivotAgreementCheck 42640 80 = true := by
  decide +kernel

private theorem agreementGroup044_leaf06 : FlatLead.scan pivotAgreementCheck 42720 80 = true := by
  decide +kernel

private theorem agreementGroup044_leaf07 : FlatLead.scan pivotAgreementCheck 42800 80 = true := by
  decide +kernel

private theorem agreementGroup044_leaf08 : FlatLead.scan pivotAgreementCheck 42880 80 = true := by
  decide +kernel

private theorem agreementGroup044_leaf09 : FlatLead.scan pivotAgreementCheck 42960 80 = true := by
  decide +kernel

private theorem agreementGroup044_leaf10 : FlatLead.scan pivotAgreementCheck 43040 80 = true := by
  decide +kernel

private theorem agreementGroup044_leaf11 : FlatLead.scan pivotAgreementCheck 43120 80 = true := by
  decide +kernel

theorem agreementGroup044 : FlatLead.scan pivotAgreementCheck 42240 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42240) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42240) (left := 80) (right := 160)
    agreementGroup044_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42320) (left := 80) (right := 80)
    agreementGroup044_leaf01 agreementGroup044_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42480) (left := 80) (right := 160)
    agreementGroup044_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42560) (left := 80) (right := 80)
    agreementGroup044_leaf04 agreementGroup044_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42720) (left := 80) (right := 160)
    agreementGroup044_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42800) (left := 80) (right := 80)
    agreementGroup044_leaf07 agreementGroup044_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 42960) (left := 80) (right := 160)
    agreementGroup044_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43040) (left := 80) (right := 80)
    agreementGroup044_leaf10 agreementGroup044_leaf11))))

end Elkies28.FinalProof
