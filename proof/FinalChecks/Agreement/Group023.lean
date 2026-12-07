import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup023_leaf00 : FlatLead.scan pivotAgreementCheck 22080 80 = true := by
  decide +kernel

private theorem agreementGroup023_leaf01 : FlatLead.scan pivotAgreementCheck 22160 80 = true := by
  decide +kernel

private theorem agreementGroup023_leaf02 : FlatLead.scan pivotAgreementCheck 22240 80 = true := by
  decide +kernel

private theorem agreementGroup023_leaf03 : FlatLead.scan pivotAgreementCheck 22320 80 = true := by
  decide +kernel

private theorem agreementGroup023_leaf04 : FlatLead.scan pivotAgreementCheck 22400 80 = true := by
  decide +kernel

private theorem agreementGroup023_leaf05 : FlatLead.scan pivotAgreementCheck 22480 80 = true := by
  decide +kernel

private theorem agreementGroup023_leaf06 : FlatLead.scan pivotAgreementCheck 22560 80 = true := by
  decide +kernel

private theorem agreementGroup023_leaf07 : FlatLead.scan pivotAgreementCheck 22640 80 = true := by
  decide +kernel

private theorem agreementGroup023_leaf08 : FlatLead.scan pivotAgreementCheck 22720 80 = true := by
  decide +kernel

private theorem agreementGroup023_leaf09 : FlatLead.scan pivotAgreementCheck 22800 80 = true := by
  decide +kernel

private theorem agreementGroup023_leaf10 : FlatLead.scan pivotAgreementCheck 22880 80 = true := by
  decide +kernel

private theorem agreementGroup023_leaf11 : FlatLead.scan pivotAgreementCheck 22960 80 = true := by
  decide +kernel

theorem agreementGroup023 : FlatLead.scan pivotAgreementCheck 22080 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22080) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22080) (left := 80) (right := 160)
    agreementGroup023_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22160) (left := 80) (right := 80)
    agreementGroup023_leaf01 agreementGroup023_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22320) (left := 80) (right := 160)
    agreementGroup023_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22400) (left := 80) (right := 80)
    agreementGroup023_leaf04 agreementGroup023_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22560) (left := 80) (right := 160)
    agreementGroup023_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22640) (left := 80) (right := 80)
    agreementGroup023_leaf07 agreementGroup023_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22800) (left := 80) (right := 160)
    agreementGroup023_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22880) (left := 80) (right := 80)
    agreementGroup023_leaf10 agreementGroup023_leaf11))))

end Elkies28.FinalProof
