import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup056_leaf00 : FlatLead.scan pivotAgreementCheck 53760 80 = true := by
  decide +kernel

private theorem agreementGroup056_leaf01 : FlatLead.scan pivotAgreementCheck 53840 80 = true := by
  decide +kernel

private theorem agreementGroup056_leaf02 : FlatLead.scan pivotAgreementCheck 53920 80 = true := by
  decide +kernel

private theorem agreementGroup056_leaf03 : FlatLead.scan pivotAgreementCheck 54000 80 = true := by
  decide +kernel

private theorem agreementGroup056_leaf04 : FlatLead.scan pivotAgreementCheck 54080 80 = true := by
  decide +kernel

private theorem agreementGroup056_leaf05 : FlatLead.scan pivotAgreementCheck 54160 80 = true := by
  decide +kernel

private theorem agreementGroup056_leaf06 : FlatLead.scan pivotAgreementCheck 54240 80 = true := by
  decide +kernel

private theorem agreementGroup056_leaf07 : FlatLead.scan pivotAgreementCheck 54320 80 = true := by
  decide +kernel

private theorem agreementGroup056_leaf08 : FlatLead.scan pivotAgreementCheck 54400 80 = true := by
  decide +kernel

private theorem agreementGroup056_leaf09 : FlatLead.scan pivotAgreementCheck 54480 80 = true := by
  decide +kernel

private theorem agreementGroup056_leaf10 : FlatLead.scan pivotAgreementCheck 54560 80 = true := by
  decide +kernel

private theorem agreementGroup056_leaf11 : FlatLead.scan pivotAgreementCheck 54640 80 = true := by
  decide +kernel

theorem agreementGroup056 : FlatLead.scan pivotAgreementCheck 53760 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53760) (left := 80) (right := 160)
    agreementGroup056_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53840) (left := 80) (right := 80)
    agreementGroup056_leaf01 agreementGroup056_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54000) (left := 80) (right := 160)
    agreementGroup056_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54080) (left := 80) (right := 80)
    agreementGroup056_leaf04 agreementGroup056_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54240) (left := 80) (right := 160)
    agreementGroup056_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54320) (left := 80) (right := 80)
    agreementGroup056_leaf07 agreementGroup056_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54480) (left := 80) (right := 160)
    agreementGroup056_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54560) (left := 80) (right := 80)
    agreementGroup056_leaf10 agreementGroup056_leaf11))))

end Elkies28.FinalProof
