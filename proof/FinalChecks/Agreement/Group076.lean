import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup076_leaf00 : FlatLead.scan pivotAgreementCheck 72960 80 = true := by
  decide +kernel

private theorem agreementGroup076_leaf01 : FlatLead.scan pivotAgreementCheck 73040 80 = true := by
  decide +kernel

private theorem agreementGroup076_leaf02 : FlatLead.scan pivotAgreementCheck 73120 80 = true := by
  decide +kernel

private theorem agreementGroup076_leaf03 : FlatLead.scan pivotAgreementCheck 73200 80 = true := by
  decide +kernel

private theorem agreementGroup076_leaf04 : FlatLead.scan pivotAgreementCheck 73280 80 = true := by
  decide +kernel

private theorem agreementGroup076_leaf05 : FlatLead.scan pivotAgreementCheck 73360 80 = true := by
  decide +kernel

private theorem agreementGroup076_leaf06 : FlatLead.scan pivotAgreementCheck 73440 80 = true := by
  decide +kernel

private theorem agreementGroup076_leaf07 : FlatLead.scan pivotAgreementCheck 73520 80 = true := by
  decide +kernel

private theorem agreementGroup076_leaf08 : FlatLead.scan pivotAgreementCheck 73600 80 = true := by
  decide +kernel

private theorem agreementGroup076_leaf09 : FlatLead.scan pivotAgreementCheck 73680 80 = true := by
  decide +kernel

private theorem agreementGroup076_leaf10 : FlatLead.scan pivotAgreementCheck 73760 80 = true := by
  decide +kernel

private theorem agreementGroup076_leaf11 : FlatLead.scan pivotAgreementCheck 73840 80 = true := by
  decide +kernel

theorem agreementGroup076 : FlatLead.scan pivotAgreementCheck 72960 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72960) (left := 80) (right := 160)
    agreementGroup076_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 73040) (left := 80) (right := 80)
    agreementGroup076_leaf01 agreementGroup076_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 73200) (left := 80) (right := 160)
    agreementGroup076_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 73280) (left := 80) (right := 80)
    agreementGroup076_leaf04 agreementGroup076_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 73440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 73440) (left := 80) (right := 160)
    agreementGroup076_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 73520) (left := 80) (right := 80)
    agreementGroup076_leaf07 agreementGroup076_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 73680) (left := 80) (right := 160)
    agreementGroup076_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 73760) (left := 80) (right := 80)
    agreementGroup076_leaf10 agreementGroup076_leaf11))))

end Elkies28.FinalProof
