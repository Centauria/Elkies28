import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup040_leaf00 : FlatLead.scan pivotAgreementCheck 38400 80 = true := by
  decide +kernel

private theorem agreementGroup040_leaf01 : FlatLead.scan pivotAgreementCheck 38480 80 = true := by
  decide +kernel

private theorem agreementGroup040_leaf02 : FlatLead.scan pivotAgreementCheck 38560 80 = true := by
  decide +kernel

private theorem agreementGroup040_leaf03 : FlatLead.scan pivotAgreementCheck 38640 80 = true := by
  decide +kernel

private theorem agreementGroup040_leaf04 : FlatLead.scan pivotAgreementCheck 38720 80 = true := by
  decide +kernel

private theorem agreementGroup040_leaf05 : FlatLead.scan pivotAgreementCheck 38800 80 = true := by
  decide +kernel

private theorem agreementGroup040_leaf06 : FlatLead.scan pivotAgreementCheck 38880 80 = true := by
  decide +kernel

private theorem agreementGroup040_leaf07 : FlatLead.scan pivotAgreementCheck 38960 80 = true := by
  decide +kernel

private theorem agreementGroup040_leaf08 : FlatLead.scan pivotAgreementCheck 39040 80 = true := by
  decide +kernel

private theorem agreementGroup040_leaf09 : FlatLead.scan pivotAgreementCheck 39120 80 = true := by
  decide +kernel

private theorem agreementGroup040_leaf10 : FlatLead.scan pivotAgreementCheck 39200 80 = true := by
  decide +kernel

private theorem agreementGroup040_leaf11 : FlatLead.scan pivotAgreementCheck 39280 80 = true := by
  decide +kernel

theorem agreementGroup040 : FlatLead.scan pivotAgreementCheck 38400 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38400) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38400) (left := 80) (right := 160)
    agreementGroup040_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38480) (left := 80) (right := 80)
    agreementGroup040_leaf01 agreementGroup040_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38640) (left := 80) (right := 160)
    agreementGroup040_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38720) (left := 80) (right := 80)
    agreementGroup040_leaf04 agreementGroup040_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38880) (left := 80) (right := 160)
    agreementGroup040_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38960) (left := 80) (right := 80)
    agreementGroup040_leaf07 agreementGroup040_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39120) (left := 80) (right := 160)
    agreementGroup040_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39200) (left := 80) (right := 80)
    agreementGroup040_leaf10 agreementGroup040_leaf11))))

end Elkies28.FinalProof
