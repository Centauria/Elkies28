import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup080_leaf00 : FlatLead.scan pivotAgreementCheck 76800 80 = true := by
  decide +kernel

private theorem agreementGroup080_leaf01 : FlatLead.scan pivotAgreementCheck 76880 80 = true := by
  decide +kernel

private theorem agreementGroup080_leaf02 : FlatLead.scan pivotAgreementCheck 76960 80 = true := by
  decide +kernel

private theorem agreementGroup080_leaf03 : FlatLead.scan pivotAgreementCheck 77040 80 = true := by
  decide +kernel

private theorem agreementGroup080_leaf04 : FlatLead.scan pivotAgreementCheck 77120 80 = true := by
  decide +kernel

private theorem agreementGroup080_leaf05 : FlatLead.scan pivotAgreementCheck 77200 80 = true := by
  decide +kernel

private theorem agreementGroup080_leaf06 : FlatLead.scan pivotAgreementCheck 77280 80 = true := by
  decide +kernel

private theorem agreementGroup080_leaf07 : FlatLead.scan pivotAgreementCheck 77360 80 = true := by
  decide +kernel

private theorem agreementGroup080_leaf08 : FlatLead.scan pivotAgreementCheck 77440 80 = true := by
  decide +kernel

private theorem agreementGroup080_leaf09 : FlatLead.scan pivotAgreementCheck 77520 80 = true := by
  decide +kernel

private theorem agreementGroup080_leaf10 : FlatLead.scan pivotAgreementCheck 77600 80 = true := by
  decide +kernel

private theorem agreementGroup080_leaf11 : FlatLead.scan pivotAgreementCheck 77680 80 = true := by
  decide +kernel

theorem agreementGroup080 : FlatLead.scan pivotAgreementCheck 76800 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 76800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 76800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 76800) (left := 80) (right := 160)
    agreementGroup080_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 76880) (left := 80) (right := 80)
    agreementGroup080_leaf01 agreementGroup080_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77040) (left := 80) (right := 160)
    agreementGroup080_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77120) (left := 80) (right := 80)
    agreementGroup080_leaf04 agreementGroup080_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77280) (left := 80) (right := 160)
    agreementGroup080_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77360) (left := 80) (right := 80)
    agreementGroup080_leaf07 agreementGroup080_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77520) (left := 80) (right := 160)
    agreementGroup080_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77600) (left := 80) (right := 80)
    agreementGroup080_leaf10 agreementGroup080_leaf11))))

end Elkies28.FinalProof
