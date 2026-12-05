import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup070_leaf00 : FlatLead.scan pivotAgreementCheck 67200 80 = true := by
  decide +kernel

private theorem agreementGroup070_leaf01 : FlatLead.scan pivotAgreementCheck 67280 80 = true := by
  decide +kernel

private theorem agreementGroup070_leaf02 : FlatLead.scan pivotAgreementCheck 67360 80 = true := by
  decide +kernel

private theorem agreementGroup070_leaf03 : FlatLead.scan pivotAgreementCheck 67440 80 = true := by
  decide +kernel

private theorem agreementGroup070_leaf04 : FlatLead.scan pivotAgreementCheck 67520 80 = true := by
  decide +kernel

private theorem agreementGroup070_leaf05 : FlatLead.scan pivotAgreementCheck 67600 80 = true := by
  decide +kernel

private theorem agreementGroup070_leaf06 : FlatLead.scan pivotAgreementCheck 67680 80 = true := by
  decide +kernel

private theorem agreementGroup070_leaf07 : FlatLead.scan pivotAgreementCheck 67760 80 = true := by
  decide +kernel

private theorem agreementGroup070_leaf08 : FlatLead.scan pivotAgreementCheck 67840 80 = true := by
  decide +kernel

private theorem agreementGroup070_leaf09 : FlatLead.scan pivotAgreementCheck 67920 80 = true := by
  decide +kernel

private theorem agreementGroup070_leaf10 : FlatLead.scan pivotAgreementCheck 68000 80 = true := by
  decide +kernel

private theorem agreementGroup070_leaf11 : FlatLead.scan pivotAgreementCheck 68080 80 = true := by
  decide +kernel

theorem agreementGroup070 : FlatLead.scan pivotAgreementCheck 67200 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67200) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67200) (left := 80) (right := 160)
    agreementGroup070_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67280) (left := 80) (right := 80)
    agreementGroup070_leaf01 agreementGroup070_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67440) (left := 80) (right := 160)
    agreementGroup070_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67520) (left := 80) (right := 80)
    agreementGroup070_leaf04 agreementGroup070_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67680) (left := 80) (right := 160)
    agreementGroup070_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67760) (left := 80) (right := 80)
    agreementGroup070_leaf07 agreementGroup070_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67920) (left := 80) (right := 160)
    agreementGroup070_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68000) (left := 80) (right := 80)
    agreementGroup070_leaf10 agreementGroup070_leaf11))))

end Elkies28.FinalProof
