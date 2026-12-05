import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup069_leaf00 : FlatLead.scan pivotAgreementCheck 66240 80 = true := by
  decide +kernel

private theorem agreementGroup069_leaf01 : FlatLead.scan pivotAgreementCheck 66320 80 = true := by
  decide +kernel

private theorem agreementGroup069_leaf02 : FlatLead.scan pivotAgreementCheck 66400 80 = true := by
  decide +kernel

private theorem agreementGroup069_leaf03 : FlatLead.scan pivotAgreementCheck 66480 80 = true := by
  decide +kernel

private theorem agreementGroup069_leaf04 : FlatLead.scan pivotAgreementCheck 66560 80 = true := by
  decide +kernel

private theorem agreementGroup069_leaf05 : FlatLead.scan pivotAgreementCheck 66640 80 = true := by
  decide +kernel

private theorem agreementGroup069_leaf06 : FlatLead.scan pivotAgreementCheck 66720 80 = true := by
  decide +kernel

private theorem agreementGroup069_leaf07 : FlatLead.scan pivotAgreementCheck 66800 80 = true := by
  decide +kernel

private theorem agreementGroup069_leaf08 : FlatLead.scan pivotAgreementCheck 66880 80 = true := by
  decide +kernel

private theorem agreementGroup069_leaf09 : FlatLead.scan pivotAgreementCheck 66960 80 = true := by
  decide +kernel

private theorem agreementGroup069_leaf10 : FlatLead.scan pivotAgreementCheck 67040 80 = true := by
  decide +kernel

private theorem agreementGroup069_leaf11 : FlatLead.scan pivotAgreementCheck 67120 80 = true := by
  decide +kernel

theorem agreementGroup069 : FlatLead.scan pivotAgreementCheck 66240 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66240) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66240) (left := 80) (right := 160)
    agreementGroup069_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66320) (left := 80) (right := 80)
    agreementGroup069_leaf01 agreementGroup069_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66480) (left := 80) (right := 160)
    agreementGroup069_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66560) (left := 80) (right := 80)
    agreementGroup069_leaf04 agreementGroup069_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66720) (left := 80) (right := 160)
    agreementGroup069_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66800) (left := 80) (right := 80)
    agreementGroup069_leaf07 agreementGroup069_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66960) (left := 80) (right := 160)
    agreementGroup069_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67040) (left := 80) (right := 80)
    agreementGroup069_leaf10 agreementGroup069_leaf11))))

end Elkies28.FinalProof
