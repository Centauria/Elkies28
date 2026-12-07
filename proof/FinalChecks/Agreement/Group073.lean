import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup073_leaf00 : FlatLead.scan pivotAgreementCheck 70080 80 = true := by
  decide +kernel

private theorem agreementGroup073_leaf01 : FlatLead.scan pivotAgreementCheck 70160 80 = true := by
  decide +kernel

private theorem agreementGroup073_leaf02 : FlatLead.scan pivotAgreementCheck 70240 80 = true := by
  decide +kernel

private theorem agreementGroup073_leaf03 : FlatLead.scan pivotAgreementCheck 70320 80 = true := by
  decide +kernel

private theorem agreementGroup073_leaf04 : FlatLead.scan pivotAgreementCheck 70400 80 = true := by
  decide +kernel

private theorem agreementGroup073_leaf05 : FlatLead.scan pivotAgreementCheck 70480 80 = true := by
  decide +kernel

private theorem agreementGroup073_leaf06 : FlatLead.scan pivotAgreementCheck 70560 80 = true := by
  decide +kernel

private theorem agreementGroup073_leaf07 : FlatLead.scan pivotAgreementCheck 70640 80 = true := by
  decide +kernel

private theorem agreementGroup073_leaf08 : FlatLead.scan pivotAgreementCheck 70720 80 = true := by
  decide +kernel

private theorem agreementGroup073_leaf09 : FlatLead.scan pivotAgreementCheck 70800 80 = true := by
  decide +kernel

private theorem agreementGroup073_leaf10 : FlatLead.scan pivotAgreementCheck 70880 80 = true := by
  decide +kernel

private theorem agreementGroup073_leaf11 : FlatLead.scan pivotAgreementCheck 70960 80 = true := by
  decide +kernel

theorem agreementGroup073 : FlatLead.scan pivotAgreementCheck 70080 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70080) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70080) (left := 80) (right := 160)
    agreementGroup073_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70160) (left := 80) (right := 80)
    agreementGroup073_leaf01 agreementGroup073_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70320) (left := 80) (right := 160)
    agreementGroup073_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70400) (left := 80) (right := 80)
    agreementGroup073_leaf04 agreementGroup073_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70560) (left := 80) (right := 160)
    agreementGroup073_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70640) (left := 80) (right := 80)
    agreementGroup073_leaf07 agreementGroup073_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70800) (left := 80) (right := 160)
    agreementGroup073_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70880) (left := 80) (right := 80)
    agreementGroup073_leaf10 agreementGroup073_leaf11))))

end Elkies28.FinalProof
