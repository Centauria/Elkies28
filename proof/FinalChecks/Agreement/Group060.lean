import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup060_leaf00 : FlatLead.scan pivotAgreementCheck 57600 80 = true := by
  decide +kernel

private theorem agreementGroup060_leaf01 : FlatLead.scan pivotAgreementCheck 57680 80 = true := by
  decide +kernel

private theorem agreementGroup060_leaf02 : FlatLead.scan pivotAgreementCheck 57760 80 = true := by
  decide +kernel

private theorem agreementGroup060_leaf03 : FlatLead.scan pivotAgreementCheck 57840 80 = true := by
  decide +kernel

private theorem agreementGroup060_leaf04 : FlatLead.scan pivotAgreementCheck 57920 80 = true := by
  decide +kernel

private theorem agreementGroup060_leaf05 : FlatLead.scan pivotAgreementCheck 58000 80 = true := by
  decide +kernel

private theorem agreementGroup060_leaf06 : FlatLead.scan pivotAgreementCheck 58080 80 = true := by
  decide +kernel

private theorem agreementGroup060_leaf07 : FlatLead.scan pivotAgreementCheck 58160 80 = true := by
  decide +kernel

private theorem agreementGroup060_leaf08 : FlatLead.scan pivotAgreementCheck 58240 80 = true := by
  decide +kernel

private theorem agreementGroup060_leaf09 : FlatLead.scan pivotAgreementCheck 58320 80 = true := by
  decide +kernel

private theorem agreementGroup060_leaf10 : FlatLead.scan pivotAgreementCheck 58400 80 = true := by
  decide +kernel

private theorem agreementGroup060_leaf11 : FlatLead.scan pivotAgreementCheck 58480 80 = true := by
  decide +kernel

theorem agreementGroup060 : FlatLead.scan pivotAgreementCheck 57600 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57600) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57600) (left := 80) (right := 160)
    agreementGroup060_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57680) (left := 80) (right := 80)
    agreementGroup060_leaf01 agreementGroup060_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57840) (left := 80) (right := 160)
    agreementGroup060_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57920) (left := 80) (right := 80)
    agreementGroup060_leaf04 agreementGroup060_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 58080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 58080) (left := 80) (right := 160)
    agreementGroup060_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 58160) (left := 80) (right := 80)
    agreementGroup060_leaf07 agreementGroup060_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 58320) (left := 80) (right := 160)
    agreementGroup060_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 58400) (left := 80) (right := 80)
    agreementGroup060_leaf10 agreementGroup060_leaf11))))

end Elkies28.FinalProof
