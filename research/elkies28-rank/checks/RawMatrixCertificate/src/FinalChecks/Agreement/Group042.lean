import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup042_leaf00 : FlatLead.scan pivotAgreementCheck 40320 80 = true := by
  decide +kernel

private theorem agreementGroup042_leaf01 : FlatLead.scan pivotAgreementCheck 40400 80 = true := by
  decide +kernel

private theorem agreementGroup042_leaf02 : FlatLead.scan pivotAgreementCheck 40480 80 = true := by
  decide +kernel

private theorem agreementGroup042_leaf03 : FlatLead.scan pivotAgreementCheck 40560 80 = true := by
  decide +kernel

private theorem agreementGroup042_leaf04 : FlatLead.scan pivotAgreementCheck 40640 80 = true := by
  decide +kernel

private theorem agreementGroup042_leaf05 : FlatLead.scan pivotAgreementCheck 40720 80 = true := by
  decide +kernel

private theorem agreementGroup042_leaf06 : FlatLead.scan pivotAgreementCheck 40800 80 = true := by
  decide +kernel

private theorem agreementGroup042_leaf07 : FlatLead.scan pivotAgreementCheck 40880 80 = true := by
  decide +kernel

private theorem agreementGroup042_leaf08 : FlatLead.scan pivotAgreementCheck 40960 80 = true := by
  decide +kernel

private theorem agreementGroup042_leaf09 : FlatLead.scan pivotAgreementCheck 41040 80 = true := by
  decide +kernel

private theorem agreementGroup042_leaf10 : FlatLead.scan pivotAgreementCheck 41120 80 = true := by
  decide +kernel

private theorem agreementGroup042_leaf11 : FlatLead.scan pivotAgreementCheck 41200 80 = true := by
  decide +kernel

theorem agreementGroup042 : FlatLead.scan pivotAgreementCheck 40320 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 40320) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 40320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 40320) (left := 80) (right := 160)
    agreementGroup042_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 40400) (left := 80) (right := 80)
    agreementGroup042_leaf01 agreementGroup042_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 40560) (left := 80) (right := 160)
    agreementGroup042_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 40640) (left := 80) (right := 80)
    agreementGroup042_leaf04 agreementGroup042_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 40800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 40800) (left := 80) (right := 160)
    agreementGroup042_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 40880) (left := 80) (right := 80)
    agreementGroup042_leaf07 agreementGroup042_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41040) (left := 80) (right := 160)
    agreementGroup042_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41120) (left := 80) (right := 80)
    agreementGroup042_leaf10 agreementGroup042_leaf11))))

end Elkies28.FinalProof
