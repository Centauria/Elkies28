import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup028_leaf00 : FlatLead.scan pivotAgreementCheck 26880 80 = true := by
  decide +kernel

private theorem agreementGroup028_leaf01 : FlatLead.scan pivotAgreementCheck 26960 80 = true := by
  decide +kernel

private theorem agreementGroup028_leaf02 : FlatLead.scan pivotAgreementCheck 27040 80 = true := by
  decide +kernel

private theorem agreementGroup028_leaf03 : FlatLead.scan pivotAgreementCheck 27120 80 = true := by
  decide +kernel

private theorem agreementGroup028_leaf04 : FlatLead.scan pivotAgreementCheck 27200 80 = true := by
  decide +kernel

private theorem agreementGroup028_leaf05 : FlatLead.scan pivotAgreementCheck 27280 80 = true := by
  decide +kernel

private theorem agreementGroup028_leaf06 : FlatLead.scan pivotAgreementCheck 27360 80 = true := by
  decide +kernel

private theorem agreementGroup028_leaf07 : FlatLead.scan pivotAgreementCheck 27440 80 = true := by
  decide +kernel

private theorem agreementGroup028_leaf08 : FlatLead.scan pivotAgreementCheck 27520 80 = true := by
  decide +kernel

private theorem agreementGroup028_leaf09 : FlatLead.scan pivotAgreementCheck 27600 80 = true := by
  decide +kernel

private theorem agreementGroup028_leaf10 : FlatLead.scan pivotAgreementCheck 27680 80 = true := by
  decide +kernel

private theorem agreementGroup028_leaf11 : FlatLead.scan pivotAgreementCheck 27760 80 = true := by
  decide +kernel

theorem agreementGroup028 : FlatLead.scan pivotAgreementCheck 26880 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26880) (left := 80) (right := 160)
    agreementGroup028_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 26960) (left := 80) (right := 80)
    agreementGroup028_leaf01 agreementGroup028_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27120) (left := 80) (right := 160)
    agreementGroup028_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27200) (left := 80) (right := 80)
    agreementGroup028_leaf04 agreementGroup028_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27360) (left := 80) (right := 160)
    agreementGroup028_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27440) (left := 80) (right := 80)
    agreementGroup028_leaf07 agreementGroup028_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27600) (left := 80) (right := 160)
    agreementGroup028_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27680) (left := 80) (right := 80)
    agreementGroup028_leaf10 agreementGroup028_leaf11))))

end Elkies28.FinalProof
