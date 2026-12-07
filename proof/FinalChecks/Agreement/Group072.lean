import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup072_leaf00 : FlatLead.scan pivotAgreementCheck 69120 80 = true := by
  decide +kernel

private theorem agreementGroup072_leaf01 : FlatLead.scan pivotAgreementCheck 69200 80 = true := by
  decide +kernel

private theorem agreementGroup072_leaf02 : FlatLead.scan pivotAgreementCheck 69280 80 = true := by
  decide +kernel

private theorem agreementGroup072_leaf03 : FlatLead.scan pivotAgreementCheck 69360 80 = true := by
  decide +kernel

private theorem agreementGroup072_leaf04 : FlatLead.scan pivotAgreementCheck 69440 80 = true := by
  decide +kernel

private theorem agreementGroup072_leaf05 : FlatLead.scan pivotAgreementCheck 69520 80 = true := by
  decide +kernel

private theorem agreementGroup072_leaf06 : FlatLead.scan pivotAgreementCheck 69600 80 = true := by
  decide +kernel

private theorem agreementGroup072_leaf07 : FlatLead.scan pivotAgreementCheck 69680 80 = true := by
  decide +kernel

private theorem agreementGroup072_leaf08 : FlatLead.scan pivotAgreementCheck 69760 80 = true := by
  decide +kernel

private theorem agreementGroup072_leaf09 : FlatLead.scan pivotAgreementCheck 69840 80 = true := by
  decide +kernel

private theorem agreementGroup072_leaf10 : FlatLead.scan pivotAgreementCheck 69920 80 = true := by
  decide +kernel

private theorem agreementGroup072_leaf11 : FlatLead.scan pivotAgreementCheck 70000 80 = true := by
  decide +kernel

theorem agreementGroup072 : FlatLead.scan pivotAgreementCheck 69120 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 69120) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 69120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 69120) (left := 80) (right := 160)
    agreementGroup072_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 69200) (left := 80) (right := 80)
    agreementGroup072_leaf01 agreementGroup072_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 69360) (left := 80) (right := 160)
    agreementGroup072_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 69440) (left := 80) (right := 80)
    agreementGroup072_leaf04 agreementGroup072_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 69600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 69600) (left := 80) (right := 160)
    agreementGroup072_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 69680) (left := 80) (right := 80)
    agreementGroup072_leaf07 agreementGroup072_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 69840) (left := 80) (right := 160)
    agreementGroup072_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 69920) (left := 80) (right := 80)
    agreementGroup072_leaf10 agreementGroup072_leaf11))))

end Elkies28.FinalProof
