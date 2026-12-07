import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup062_leaf00 : FlatLead.scan pivotAgreementCheck 59520 80 = true := by
  decide +kernel

private theorem agreementGroup062_leaf01 : FlatLead.scan pivotAgreementCheck 59600 80 = true := by
  decide +kernel

private theorem agreementGroup062_leaf02 : FlatLead.scan pivotAgreementCheck 59680 80 = true := by
  decide +kernel

private theorem agreementGroup062_leaf03 : FlatLead.scan pivotAgreementCheck 59760 80 = true := by
  decide +kernel

private theorem agreementGroup062_leaf04 : FlatLead.scan pivotAgreementCheck 59840 80 = true := by
  decide +kernel

private theorem agreementGroup062_leaf05 : FlatLead.scan pivotAgreementCheck 59920 80 = true := by
  decide +kernel

private theorem agreementGroup062_leaf06 : FlatLead.scan pivotAgreementCheck 60000 80 = true := by
  decide +kernel

private theorem agreementGroup062_leaf07 : FlatLead.scan pivotAgreementCheck 60080 80 = true := by
  decide +kernel

private theorem agreementGroup062_leaf08 : FlatLead.scan pivotAgreementCheck 60160 80 = true := by
  decide +kernel

private theorem agreementGroup062_leaf09 : FlatLead.scan pivotAgreementCheck 60240 80 = true := by
  decide +kernel

private theorem agreementGroup062_leaf10 : FlatLead.scan pivotAgreementCheck 60320 80 = true := by
  decide +kernel

private theorem agreementGroup062_leaf11 : FlatLead.scan pivotAgreementCheck 60400 80 = true := by
  decide +kernel

theorem agreementGroup062 : FlatLead.scan pivotAgreementCheck 59520 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59520) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59520) (left := 80) (right := 160)
    agreementGroup062_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59600) (left := 80) (right := 80)
    agreementGroup062_leaf01 agreementGroup062_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59760) (left := 80) (right := 160)
    agreementGroup062_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59840) (left := 80) (right := 80)
    agreementGroup062_leaf04 agreementGroup062_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60000) (left := 80) (right := 160)
    agreementGroup062_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60080) (left := 80) (right := 80)
    agreementGroup062_leaf07 agreementGroup062_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60240) (left := 80) (right := 160)
    agreementGroup062_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60320) (left := 80) (right := 80)
    agreementGroup062_leaf10 agreementGroup062_leaf11))))

end Elkies28.FinalProof
