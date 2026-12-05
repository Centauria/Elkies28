import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup005_leaf00 : FlatLead.scan pivotAgreementCheck 4800 80 = true := by
  decide +kernel

private theorem agreementGroup005_leaf01 : FlatLead.scan pivotAgreementCheck 4880 80 = true := by
  decide +kernel

private theorem agreementGroup005_leaf02 : FlatLead.scan pivotAgreementCheck 4960 80 = true := by
  decide +kernel

private theorem agreementGroup005_leaf03 : FlatLead.scan pivotAgreementCheck 5040 80 = true := by
  decide +kernel

private theorem agreementGroup005_leaf04 : FlatLead.scan pivotAgreementCheck 5120 80 = true := by
  decide +kernel

private theorem agreementGroup005_leaf05 : FlatLead.scan pivotAgreementCheck 5200 80 = true := by
  decide +kernel

private theorem agreementGroup005_leaf06 : FlatLead.scan pivotAgreementCheck 5280 80 = true := by
  decide +kernel

private theorem agreementGroup005_leaf07 : FlatLead.scan pivotAgreementCheck 5360 80 = true := by
  decide +kernel

private theorem agreementGroup005_leaf08 : FlatLead.scan pivotAgreementCheck 5440 80 = true := by
  decide +kernel

private theorem agreementGroup005_leaf09 : FlatLead.scan pivotAgreementCheck 5520 80 = true := by
  decide +kernel

private theorem agreementGroup005_leaf10 : FlatLead.scan pivotAgreementCheck 5600 80 = true := by
  decide +kernel

private theorem agreementGroup005_leaf11 : FlatLead.scan pivotAgreementCheck 5680 80 = true := by
  decide +kernel

theorem agreementGroup005 : FlatLead.scan pivotAgreementCheck 4800 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4800) (left := 80) (right := 160)
    agreementGroup005_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4880) (left := 80) (right := 80)
    agreementGroup005_leaf01 agreementGroup005_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 5040) (left := 80) (right := 160)
    agreementGroup005_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 5120) (left := 80) (right := 80)
    agreementGroup005_leaf04 agreementGroup005_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 5280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 5280) (left := 80) (right := 160)
    agreementGroup005_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 5360) (left := 80) (right := 80)
    agreementGroup005_leaf07 agreementGroup005_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 5520) (left := 80) (right := 160)
    agreementGroup005_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 5600) (left := 80) (right := 80)
    agreementGroup005_leaf10 agreementGroup005_leaf11))))

end Elkies28.FinalProof
