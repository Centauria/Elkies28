import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup015_leaf00 : FlatLead.scan pivotAgreementCheck 14400 80 = true := by
  decide +kernel

private theorem agreementGroup015_leaf01 : FlatLead.scan pivotAgreementCheck 14480 80 = true := by
  decide +kernel

private theorem agreementGroup015_leaf02 : FlatLead.scan pivotAgreementCheck 14560 80 = true := by
  decide +kernel

private theorem agreementGroup015_leaf03 : FlatLead.scan pivotAgreementCheck 14640 80 = true := by
  decide +kernel

private theorem agreementGroup015_leaf04 : FlatLead.scan pivotAgreementCheck 14720 80 = true := by
  decide +kernel

private theorem agreementGroup015_leaf05 : FlatLead.scan pivotAgreementCheck 14800 80 = true := by
  decide +kernel

private theorem agreementGroup015_leaf06 : FlatLead.scan pivotAgreementCheck 14880 80 = true := by
  decide +kernel

private theorem agreementGroup015_leaf07 : FlatLead.scan pivotAgreementCheck 14960 80 = true := by
  decide +kernel

private theorem agreementGroup015_leaf08 : FlatLead.scan pivotAgreementCheck 15040 80 = true := by
  decide +kernel

private theorem agreementGroup015_leaf09 : FlatLead.scan pivotAgreementCheck 15120 80 = true := by
  decide +kernel

private theorem agreementGroup015_leaf10 : FlatLead.scan pivotAgreementCheck 15200 80 = true := by
  decide +kernel

private theorem agreementGroup015_leaf11 : FlatLead.scan pivotAgreementCheck 15280 80 = true := by
  decide +kernel

theorem agreementGroup015 : FlatLead.scan pivotAgreementCheck 14400 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14400) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14400) (left := 80) (right := 160)
    agreementGroup015_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14480) (left := 80) (right := 80)
    agreementGroup015_leaf01 agreementGroup015_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14640) (left := 80) (right := 160)
    agreementGroup015_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14720) (left := 80) (right := 80)
    agreementGroup015_leaf04 agreementGroup015_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14880) (left := 80) (right := 160)
    agreementGroup015_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14960) (left := 80) (right := 80)
    agreementGroup015_leaf07 agreementGroup015_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15120) (left := 80) (right := 160)
    agreementGroup015_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15200) (left := 80) (right := 80)
    agreementGroup015_leaf10 agreementGroup015_leaf11))))

end Elkies28.FinalProof
