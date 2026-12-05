import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup022_leaf00 : FlatLead.scan pivotAgreementCheck 21120 80 = true := by
  decide +kernel

private theorem agreementGroup022_leaf01 : FlatLead.scan pivotAgreementCheck 21200 80 = true := by
  decide +kernel

private theorem agreementGroup022_leaf02 : FlatLead.scan pivotAgreementCheck 21280 80 = true := by
  decide +kernel

private theorem agreementGroup022_leaf03 : FlatLead.scan pivotAgreementCheck 21360 80 = true := by
  decide +kernel

private theorem agreementGroup022_leaf04 : FlatLead.scan pivotAgreementCheck 21440 80 = true := by
  decide +kernel

private theorem agreementGroup022_leaf05 : FlatLead.scan pivotAgreementCheck 21520 80 = true := by
  decide +kernel

private theorem agreementGroup022_leaf06 : FlatLead.scan pivotAgreementCheck 21600 80 = true := by
  decide +kernel

private theorem agreementGroup022_leaf07 : FlatLead.scan pivotAgreementCheck 21680 80 = true := by
  decide +kernel

private theorem agreementGroup022_leaf08 : FlatLead.scan pivotAgreementCheck 21760 80 = true := by
  decide +kernel

private theorem agreementGroup022_leaf09 : FlatLead.scan pivotAgreementCheck 21840 80 = true := by
  decide +kernel

private theorem agreementGroup022_leaf10 : FlatLead.scan pivotAgreementCheck 21920 80 = true := by
  decide +kernel

private theorem agreementGroup022_leaf11 : FlatLead.scan pivotAgreementCheck 22000 80 = true := by
  decide +kernel

theorem agreementGroup022 : FlatLead.scan pivotAgreementCheck 21120 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 21120) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 21120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 21120) (left := 80) (right := 160)
    agreementGroup022_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 21200) (left := 80) (right := 80)
    agreementGroup022_leaf01 agreementGroup022_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 21360) (left := 80) (right := 160)
    agreementGroup022_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 21440) (left := 80) (right := 80)
    agreementGroup022_leaf04 agreementGroup022_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 21600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 21600) (left := 80) (right := 160)
    agreementGroup022_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 21680) (left := 80) (right := 80)
    agreementGroup022_leaf07 agreementGroup022_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 21840) (left := 80) (right := 160)
    agreementGroup022_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 21920) (left := 80) (right := 80)
    agreementGroup022_leaf10 agreementGroup022_leaf11))))

end Elkies28.FinalProof
