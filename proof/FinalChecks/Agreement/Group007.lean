import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup007_leaf00 : FlatLead.scan pivotAgreementCheck 6720 80 = true := by
  decide +kernel

private theorem agreementGroup007_leaf01 : FlatLead.scan pivotAgreementCheck 6800 80 = true := by
  decide +kernel

private theorem agreementGroup007_leaf02 : FlatLead.scan pivotAgreementCheck 6880 80 = true := by
  decide +kernel

private theorem agreementGroup007_leaf03 : FlatLead.scan pivotAgreementCheck 6960 80 = true := by
  decide +kernel

private theorem agreementGroup007_leaf04 : FlatLead.scan pivotAgreementCheck 7040 80 = true := by
  decide +kernel

private theorem agreementGroup007_leaf05 : FlatLead.scan pivotAgreementCheck 7120 80 = true := by
  decide +kernel

private theorem agreementGroup007_leaf06 : FlatLead.scan pivotAgreementCheck 7200 80 = true := by
  decide +kernel

private theorem agreementGroup007_leaf07 : FlatLead.scan pivotAgreementCheck 7280 80 = true := by
  decide +kernel

private theorem agreementGroup007_leaf08 : FlatLead.scan pivotAgreementCheck 7360 80 = true := by
  decide +kernel

private theorem agreementGroup007_leaf09 : FlatLead.scan pivotAgreementCheck 7440 80 = true := by
  decide +kernel

private theorem agreementGroup007_leaf10 : FlatLead.scan pivotAgreementCheck 7520 80 = true := by
  decide +kernel

private theorem agreementGroup007_leaf11 : FlatLead.scan pivotAgreementCheck 7600 80 = true := by
  decide +kernel

theorem agreementGroup007 : FlatLead.scan pivotAgreementCheck 6720 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6720) (left := 80) (right := 160)
    agreementGroup007_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6800) (left := 80) (right := 80)
    agreementGroup007_leaf01 agreementGroup007_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6960) (left := 80) (right := 160)
    agreementGroup007_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7040) (left := 80) (right := 80)
    agreementGroup007_leaf04 agreementGroup007_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7200) (left := 80) (right := 160)
    agreementGroup007_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7280) (left := 80) (right := 80)
    agreementGroup007_leaf07 agreementGroup007_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7440) (left := 80) (right := 160)
    agreementGroup007_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7520) (left := 80) (right := 80)
    agreementGroup007_leaf10 agreementGroup007_leaf11))))

end Elkies28.FinalProof
