import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup019_leaf00 : FlatLead.scan pivotAgreementCheck 18240 80 = true := by
  decide +kernel

private theorem agreementGroup019_leaf01 : FlatLead.scan pivotAgreementCheck 18320 80 = true := by
  decide +kernel

private theorem agreementGroup019_leaf02 : FlatLead.scan pivotAgreementCheck 18400 80 = true := by
  decide +kernel

private theorem agreementGroup019_leaf03 : FlatLead.scan pivotAgreementCheck 18480 80 = true := by
  decide +kernel

private theorem agreementGroup019_leaf04 : FlatLead.scan pivotAgreementCheck 18560 80 = true := by
  decide +kernel

private theorem agreementGroup019_leaf05 : FlatLead.scan pivotAgreementCheck 18640 80 = true := by
  decide +kernel

private theorem agreementGroup019_leaf06 : FlatLead.scan pivotAgreementCheck 18720 80 = true := by
  decide +kernel

private theorem agreementGroup019_leaf07 : FlatLead.scan pivotAgreementCheck 18800 80 = true := by
  decide +kernel

private theorem agreementGroup019_leaf08 : FlatLead.scan pivotAgreementCheck 18880 80 = true := by
  decide +kernel

private theorem agreementGroup019_leaf09 : FlatLead.scan pivotAgreementCheck 18960 80 = true := by
  decide +kernel

private theorem agreementGroup019_leaf10 : FlatLead.scan pivotAgreementCheck 19040 80 = true := by
  decide +kernel

private theorem agreementGroup019_leaf11 : FlatLead.scan pivotAgreementCheck 19120 80 = true := by
  decide +kernel

theorem agreementGroup019 : FlatLead.scan pivotAgreementCheck 18240 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18240) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18240) (left := 80) (right := 160)
    agreementGroup019_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18320) (left := 80) (right := 80)
    agreementGroup019_leaf01 agreementGroup019_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18480) (left := 80) (right := 160)
    agreementGroup019_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18560) (left := 80) (right := 80)
    agreementGroup019_leaf04 agreementGroup019_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18720) (left := 80) (right := 160)
    agreementGroup019_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18800) (left := 80) (right := 80)
    agreementGroup019_leaf07 agreementGroup019_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18960) (left := 80) (right := 160)
    agreementGroup019_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 19040) (left := 80) (right := 80)
    agreementGroup019_leaf10 agreementGroup019_leaf11))))

end Elkies28.FinalProof
