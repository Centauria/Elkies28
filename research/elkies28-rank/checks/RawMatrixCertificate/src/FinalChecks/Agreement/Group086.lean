import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup086_leaf00 : FlatLead.scan pivotAgreementCheck 82560 80 = true := by
  decide +kernel

private theorem agreementGroup086_leaf01 : FlatLead.scan pivotAgreementCheck 82640 80 = true := by
  decide +kernel

private theorem agreementGroup086_leaf02 : FlatLead.scan pivotAgreementCheck 82720 80 = true := by
  decide +kernel

private theorem agreementGroup086_leaf03 : FlatLead.scan pivotAgreementCheck 82800 80 = true := by
  decide +kernel

private theorem agreementGroup086_leaf04 : FlatLead.scan pivotAgreementCheck 82880 80 = true := by
  decide +kernel

private theorem agreementGroup086_leaf05 : FlatLead.scan pivotAgreementCheck 82960 80 = true := by
  decide +kernel

private theorem agreementGroup086_leaf06 : FlatLead.scan pivotAgreementCheck 83040 80 = true := by
  decide +kernel

private theorem agreementGroup086_leaf07 : FlatLead.scan pivotAgreementCheck 83120 80 = true := by
  decide +kernel

private theorem agreementGroup086_leaf08 : FlatLead.scan pivotAgreementCheck 83200 80 = true := by
  decide +kernel

private theorem agreementGroup086_leaf09 : FlatLead.scan pivotAgreementCheck 83280 80 = true := by
  decide +kernel

private theorem agreementGroup086_leaf10 : FlatLead.scan pivotAgreementCheck 83360 58 = true := by
  decide +kernel

theorem agreementGroup086 : FlatLead.scan pivotAgreementCheck 82560 858 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82560) (left := 400) (right := 458)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82560) (left := 160) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82560) (left := 80) (right := 80)
    agreementGroup086_leaf00 agreementGroup086_leaf01) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82720) (left := 80) (right := 160)
    agreementGroup086_leaf02 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82800) (left := 80) (right := 80)
    agreementGroup086_leaf03 agreementGroup086_leaf04))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82960) (left := 240) (right := 218)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 82960) (left := 80) (right := 160)
    agreementGroup086_leaf05 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 83040) (left := 80) (right := 80)
    agreementGroup086_leaf06 agreementGroup086_leaf07)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 83200) (left := 80) (right := 138)
    agreementGroup086_leaf08 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 83280) (left := 80) (right := 58)
    agreementGroup086_leaf09 agreementGroup086_leaf10))))

end Elkies28.FinalProof
