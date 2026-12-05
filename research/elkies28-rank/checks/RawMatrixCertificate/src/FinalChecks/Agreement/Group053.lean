import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup053_leaf00 : FlatLead.scan pivotAgreementCheck 50880 80 = true := by
  decide +kernel

private theorem agreementGroup053_leaf01 : FlatLead.scan pivotAgreementCheck 50960 80 = true := by
  decide +kernel

private theorem agreementGroup053_leaf02 : FlatLead.scan pivotAgreementCheck 51040 80 = true := by
  decide +kernel

private theorem agreementGroup053_leaf03 : FlatLead.scan pivotAgreementCheck 51120 80 = true := by
  decide +kernel

private theorem agreementGroup053_leaf04 : FlatLead.scan pivotAgreementCheck 51200 80 = true := by
  decide +kernel

private theorem agreementGroup053_leaf05 : FlatLead.scan pivotAgreementCheck 51280 80 = true := by
  decide +kernel

private theorem agreementGroup053_leaf06 : FlatLead.scan pivotAgreementCheck 51360 80 = true := by
  decide +kernel

private theorem agreementGroup053_leaf07 : FlatLead.scan pivotAgreementCheck 51440 80 = true := by
  decide +kernel

private theorem agreementGroup053_leaf08 : FlatLead.scan pivotAgreementCheck 51520 80 = true := by
  decide +kernel

private theorem agreementGroup053_leaf09 : FlatLead.scan pivotAgreementCheck 51600 80 = true := by
  decide +kernel

private theorem agreementGroup053_leaf10 : FlatLead.scan pivotAgreementCheck 51680 80 = true := by
  decide +kernel

private theorem agreementGroup053_leaf11 : FlatLead.scan pivotAgreementCheck 51760 80 = true := by
  decide +kernel

theorem agreementGroup053 : FlatLead.scan pivotAgreementCheck 50880 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50880) (left := 80) (right := 160)
    agreementGroup053_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 50960) (left := 80) (right := 80)
    agreementGroup053_leaf01 agreementGroup053_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51120) (left := 80) (right := 160)
    agreementGroup053_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51200) (left := 80) (right := 80)
    agreementGroup053_leaf04 agreementGroup053_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51360) (left := 80) (right := 160)
    agreementGroup053_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51440) (left := 80) (right := 80)
    agreementGroup053_leaf07 agreementGroup053_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51600) (left := 80) (right := 160)
    agreementGroup053_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51680) (left := 80) (right := 80)
    agreementGroup053_leaf10 agreementGroup053_leaf11))))

end Elkies28.FinalProof
