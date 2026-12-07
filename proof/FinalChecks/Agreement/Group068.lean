import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup068_leaf00 : FlatLead.scan pivotAgreementCheck 65280 80 = true := by
  decide +kernel

private theorem agreementGroup068_leaf01 : FlatLead.scan pivotAgreementCheck 65360 80 = true := by
  decide +kernel

private theorem agreementGroup068_leaf02 : FlatLead.scan pivotAgreementCheck 65440 80 = true := by
  decide +kernel

private theorem agreementGroup068_leaf03 : FlatLead.scan pivotAgreementCheck 65520 80 = true := by
  decide +kernel

private theorem agreementGroup068_leaf04 : FlatLead.scan pivotAgreementCheck 65600 80 = true := by
  decide +kernel

private theorem agreementGroup068_leaf05 : FlatLead.scan pivotAgreementCheck 65680 80 = true := by
  decide +kernel

private theorem agreementGroup068_leaf06 : FlatLead.scan pivotAgreementCheck 65760 80 = true := by
  decide +kernel

private theorem agreementGroup068_leaf07 : FlatLead.scan pivotAgreementCheck 65840 80 = true := by
  decide +kernel

private theorem agreementGroup068_leaf08 : FlatLead.scan pivotAgreementCheck 65920 80 = true := by
  decide +kernel

private theorem agreementGroup068_leaf09 : FlatLead.scan pivotAgreementCheck 66000 80 = true := by
  decide +kernel

private theorem agreementGroup068_leaf10 : FlatLead.scan pivotAgreementCheck 66080 80 = true := by
  decide +kernel

private theorem agreementGroup068_leaf11 : FlatLead.scan pivotAgreementCheck 66160 80 = true := by
  decide +kernel

theorem agreementGroup068 : FlatLead.scan pivotAgreementCheck 65280 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65280) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65280) (left := 80) (right := 160)
    agreementGroup068_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65360) (left := 80) (right := 80)
    agreementGroup068_leaf01 agreementGroup068_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65520) (left := 80) (right := 160)
    agreementGroup068_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65600) (left := 80) (right := 80)
    agreementGroup068_leaf04 agreementGroup068_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65760) (left := 80) (right := 160)
    agreementGroup068_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65840) (left := 80) (right := 80)
    agreementGroup068_leaf07 agreementGroup068_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66000) (left := 80) (right := 160)
    agreementGroup068_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 66080) (left := 80) (right := 80)
    agreementGroup068_leaf10 agreementGroup068_leaf11))))

end Elkies28.FinalProof
