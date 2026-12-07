import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup051_leaf00 : FlatLead.scan pivotAgreementCheck 48960 80 = true := by
  decide +kernel

private theorem agreementGroup051_leaf01 : FlatLead.scan pivotAgreementCheck 49040 80 = true := by
  decide +kernel

private theorem agreementGroup051_leaf02 : FlatLead.scan pivotAgreementCheck 49120 80 = true := by
  decide +kernel

private theorem agreementGroup051_leaf03 : FlatLead.scan pivotAgreementCheck 49200 80 = true := by
  decide +kernel

private theorem agreementGroup051_leaf04 : FlatLead.scan pivotAgreementCheck 49280 80 = true := by
  decide +kernel

private theorem agreementGroup051_leaf05 : FlatLead.scan pivotAgreementCheck 49360 80 = true := by
  decide +kernel

private theorem agreementGroup051_leaf06 : FlatLead.scan pivotAgreementCheck 49440 80 = true := by
  decide +kernel

private theorem agreementGroup051_leaf07 : FlatLead.scan pivotAgreementCheck 49520 80 = true := by
  decide +kernel

private theorem agreementGroup051_leaf08 : FlatLead.scan pivotAgreementCheck 49600 80 = true := by
  decide +kernel

private theorem agreementGroup051_leaf09 : FlatLead.scan pivotAgreementCheck 49680 80 = true := by
  decide +kernel

private theorem agreementGroup051_leaf10 : FlatLead.scan pivotAgreementCheck 49760 80 = true := by
  decide +kernel

private theorem agreementGroup051_leaf11 : FlatLead.scan pivotAgreementCheck 49840 80 = true := by
  decide +kernel

theorem agreementGroup051 : FlatLead.scan pivotAgreementCheck 48960 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48960) (left := 80) (right := 160)
    agreementGroup051_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49040) (left := 80) (right := 80)
    agreementGroup051_leaf01 agreementGroup051_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49200) (left := 80) (right := 160)
    agreementGroup051_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49280) (left := 80) (right := 80)
    agreementGroup051_leaf04 agreementGroup051_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49440) (left := 80) (right := 160)
    agreementGroup051_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49520) (left := 80) (right := 80)
    agreementGroup051_leaf07 agreementGroup051_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49680) (left := 80) (right := 160)
    agreementGroup051_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49760) (left := 80) (right := 80)
    agreementGroup051_leaf10 agreementGroup051_leaf11))))

end Elkies28.FinalProof
