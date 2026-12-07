import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup036_leaf00 : FlatLead.scan pivotAgreementCheck 34560 80 = true := by
  decide +kernel

private theorem agreementGroup036_leaf01 : FlatLead.scan pivotAgreementCheck 34640 80 = true := by
  decide +kernel

private theorem agreementGroup036_leaf02 : FlatLead.scan pivotAgreementCheck 34720 80 = true := by
  decide +kernel

private theorem agreementGroup036_leaf03 : FlatLead.scan pivotAgreementCheck 34800 80 = true := by
  decide +kernel

private theorem agreementGroup036_leaf04 : FlatLead.scan pivotAgreementCheck 34880 80 = true := by
  decide +kernel

private theorem agreementGroup036_leaf05 : FlatLead.scan pivotAgreementCheck 34960 80 = true := by
  decide +kernel

private theorem agreementGroup036_leaf06 : FlatLead.scan pivotAgreementCheck 35040 80 = true := by
  decide +kernel

private theorem agreementGroup036_leaf07 : FlatLead.scan pivotAgreementCheck 35120 80 = true := by
  decide +kernel

private theorem agreementGroup036_leaf08 : FlatLead.scan pivotAgreementCheck 35200 80 = true := by
  decide +kernel

private theorem agreementGroup036_leaf09 : FlatLead.scan pivotAgreementCheck 35280 80 = true := by
  decide +kernel

private theorem agreementGroup036_leaf10 : FlatLead.scan pivotAgreementCheck 35360 80 = true := by
  decide +kernel

private theorem agreementGroup036_leaf11 : FlatLead.scan pivotAgreementCheck 35440 80 = true := by
  decide +kernel

theorem agreementGroup036 : FlatLead.scan pivotAgreementCheck 34560 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 34560) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 34560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 34560) (left := 80) (right := 160)
    agreementGroup036_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 34640) (left := 80) (right := 80)
    agreementGroup036_leaf01 agreementGroup036_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 34800) (left := 80) (right := 160)
    agreementGroup036_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 34880) (left := 80) (right := 80)
    agreementGroup036_leaf04 agreementGroup036_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35040) (left := 80) (right := 160)
    agreementGroup036_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35120) (left := 80) (right := 80)
    agreementGroup036_leaf07 agreementGroup036_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35280) (left := 80) (right := 160)
    agreementGroup036_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35360) (left := 80) (right := 80)
    agreementGroup036_leaf10 agreementGroup036_leaf11))))

end Elkies28.FinalProof
