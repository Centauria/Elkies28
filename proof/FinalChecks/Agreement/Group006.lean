import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup006_leaf00 : FlatLead.scan pivotAgreementCheck 5760 80 = true := by
  decide +kernel

private theorem agreementGroup006_leaf01 : FlatLead.scan pivotAgreementCheck 5840 80 = true := by
  decide +kernel

private theorem agreementGroup006_leaf02 : FlatLead.scan pivotAgreementCheck 5920 80 = true := by
  decide +kernel

private theorem agreementGroup006_leaf03 : FlatLead.scan pivotAgreementCheck 6000 80 = true := by
  decide +kernel

private theorem agreementGroup006_leaf04 : FlatLead.scan pivotAgreementCheck 6080 80 = true := by
  decide +kernel

private theorem agreementGroup006_leaf05 : FlatLead.scan pivotAgreementCheck 6160 80 = true := by
  decide +kernel

private theorem agreementGroup006_leaf06 : FlatLead.scan pivotAgreementCheck 6240 80 = true := by
  decide +kernel

private theorem agreementGroup006_leaf07 : FlatLead.scan pivotAgreementCheck 6320 80 = true := by
  decide +kernel

private theorem agreementGroup006_leaf08 : FlatLead.scan pivotAgreementCheck 6400 80 = true := by
  decide +kernel

private theorem agreementGroup006_leaf09 : FlatLead.scan pivotAgreementCheck 6480 80 = true := by
  decide +kernel

private theorem agreementGroup006_leaf10 : FlatLead.scan pivotAgreementCheck 6560 80 = true := by
  decide +kernel

private theorem agreementGroup006_leaf11 : FlatLead.scan pivotAgreementCheck 6640 80 = true := by
  decide +kernel

theorem agreementGroup006 : FlatLead.scan pivotAgreementCheck 5760 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 5760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 5760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 5760) (left := 80) (right := 160)
    agreementGroup006_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 5840) (left := 80) (right := 80)
    agreementGroup006_leaf01 agreementGroup006_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6000) (left := 80) (right := 160)
    agreementGroup006_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6080) (left := 80) (right := 80)
    agreementGroup006_leaf04 agreementGroup006_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6240) (left := 80) (right := 160)
    agreementGroup006_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6320) (left := 80) (right := 80)
    agreementGroup006_leaf07 agreementGroup006_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6480) (left := 80) (right := 160)
    agreementGroup006_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6560) (left := 80) (right := 80)
    agreementGroup006_leaf10 agreementGroup006_leaf11))))

end Elkies28.FinalProof
