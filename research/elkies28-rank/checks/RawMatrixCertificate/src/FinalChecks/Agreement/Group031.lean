import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup031_leaf00 : FlatLead.scan pivotAgreementCheck 29760 80 = true := by
  decide +kernel

private theorem agreementGroup031_leaf01 : FlatLead.scan pivotAgreementCheck 29840 80 = true := by
  decide +kernel

private theorem agreementGroup031_leaf02 : FlatLead.scan pivotAgreementCheck 29920 80 = true := by
  decide +kernel

private theorem agreementGroup031_leaf03 : FlatLead.scan pivotAgreementCheck 30000 80 = true := by
  decide +kernel

private theorem agreementGroup031_leaf04 : FlatLead.scan pivotAgreementCheck 30080 80 = true := by
  decide +kernel

private theorem agreementGroup031_leaf05 : FlatLead.scan pivotAgreementCheck 30160 80 = true := by
  decide +kernel

private theorem agreementGroup031_leaf06 : FlatLead.scan pivotAgreementCheck 30240 80 = true := by
  decide +kernel

private theorem agreementGroup031_leaf07 : FlatLead.scan pivotAgreementCheck 30320 80 = true := by
  decide +kernel

private theorem agreementGroup031_leaf08 : FlatLead.scan pivotAgreementCheck 30400 80 = true := by
  decide +kernel

private theorem agreementGroup031_leaf09 : FlatLead.scan pivotAgreementCheck 30480 80 = true := by
  decide +kernel

private theorem agreementGroup031_leaf10 : FlatLead.scan pivotAgreementCheck 30560 80 = true := by
  decide +kernel

private theorem agreementGroup031_leaf11 : FlatLead.scan pivotAgreementCheck 30640 80 = true := by
  decide +kernel

theorem agreementGroup031 : FlatLead.scan pivotAgreementCheck 29760 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 29760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 29760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 29760) (left := 80) (right := 160)
    agreementGroup031_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 29840) (left := 80) (right := 80)
    agreementGroup031_leaf01 agreementGroup031_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30000) (left := 80) (right := 160)
    agreementGroup031_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30080) (left := 80) (right := 80)
    agreementGroup031_leaf04 agreementGroup031_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30240) (left := 80) (right := 160)
    agreementGroup031_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30320) (left := 80) (right := 80)
    agreementGroup031_leaf07 agreementGroup031_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30480) (left := 80) (right := 160)
    agreementGroup031_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30560) (left := 80) (right := 80)
    agreementGroup031_leaf10 agreementGroup031_leaf11))))

end Elkies28.FinalProof
