import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup035_leaf00 : FlatLead.scan pivotAgreementCheck 33600 80 = true := by
  decide +kernel

private theorem agreementGroup035_leaf01 : FlatLead.scan pivotAgreementCheck 33680 80 = true := by
  decide +kernel

private theorem agreementGroup035_leaf02 : FlatLead.scan pivotAgreementCheck 33760 80 = true := by
  decide +kernel

private theorem agreementGroup035_leaf03 : FlatLead.scan pivotAgreementCheck 33840 80 = true := by
  decide +kernel

private theorem agreementGroup035_leaf04 : FlatLead.scan pivotAgreementCheck 33920 80 = true := by
  decide +kernel

private theorem agreementGroup035_leaf05 : FlatLead.scan pivotAgreementCheck 34000 80 = true := by
  decide +kernel

private theorem agreementGroup035_leaf06 : FlatLead.scan pivotAgreementCheck 34080 80 = true := by
  decide +kernel

private theorem agreementGroup035_leaf07 : FlatLead.scan pivotAgreementCheck 34160 80 = true := by
  decide +kernel

private theorem agreementGroup035_leaf08 : FlatLead.scan pivotAgreementCheck 34240 80 = true := by
  decide +kernel

private theorem agreementGroup035_leaf09 : FlatLead.scan pivotAgreementCheck 34320 80 = true := by
  decide +kernel

private theorem agreementGroup035_leaf10 : FlatLead.scan pivotAgreementCheck 34400 80 = true := by
  decide +kernel

private theorem agreementGroup035_leaf11 : FlatLead.scan pivotAgreementCheck 34480 80 = true := by
  decide +kernel

theorem agreementGroup035 : FlatLead.scan pivotAgreementCheck 33600 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33600) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33600) (left := 80) (right := 160)
    agreementGroup035_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33680) (left := 80) (right := 80)
    agreementGroup035_leaf01 agreementGroup035_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33840) (left := 80) (right := 160)
    agreementGroup035_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33920) (left := 80) (right := 80)
    agreementGroup035_leaf04 agreementGroup035_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 34080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 34080) (left := 80) (right := 160)
    agreementGroup035_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 34160) (left := 80) (right := 80)
    agreementGroup035_leaf07 agreementGroup035_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 34320) (left := 80) (right := 160)
    agreementGroup035_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 34400) (left := 80) (right := 80)
    agreementGroup035_leaf10 agreementGroup035_leaf11))))

end Elkies28.FinalProof
