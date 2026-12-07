import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup048_leaf00 : FlatLead.scan pivotAgreementCheck 46080 80 = true := by
  decide +kernel

private theorem agreementGroup048_leaf01 : FlatLead.scan pivotAgreementCheck 46160 80 = true := by
  decide +kernel

private theorem agreementGroup048_leaf02 : FlatLead.scan pivotAgreementCheck 46240 80 = true := by
  decide +kernel

private theorem agreementGroup048_leaf03 : FlatLead.scan pivotAgreementCheck 46320 80 = true := by
  decide +kernel

private theorem agreementGroup048_leaf04 : FlatLead.scan pivotAgreementCheck 46400 80 = true := by
  decide +kernel

private theorem agreementGroup048_leaf05 : FlatLead.scan pivotAgreementCheck 46480 80 = true := by
  decide +kernel

private theorem agreementGroup048_leaf06 : FlatLead.scan pivotAgreementCheck 46560 80 = true := by
  decide +kernel

private theorem agreementGroup048_leaf07 : FlatLead.scan pivotAgreementCheck 46640 80 = true := by
  decide +kernel

private theorem agreementGroup048_leaf08 : FlatLead.scan pivotAgreementCheck 46720 80 = true := by
  decide +kernel

private theorem agreementGroup048_leaf09 : FlatLead.scan pivotAgreementCheck 46800 80 = true := by
  decide +kernel

private theorem agreementGroup048_leaf10 : FlatLead.scan pivotAgreementCheck 46880 80 = true := by
  decide +kernel

private theorem agreementGroup048_leaf11 : FlatLead.scan pivotAgreementCheck 46960 80 = true := by
  decide +kernel

theorem agreementGroup048 : FlatLead.scan pivotAgreementCheck 46080 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46080) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46080) (left := 80) (right := 160)
    agreementGroup048_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46160) (left := 80) (right := 80)
    agreementGroup048_leaf01 agreementGroup048_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46320) (left := 80) (right := 160)
    agreementGroup048_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46400) (left := 80) (right := 80)
    agreementGroup048_leaf04 agreementGroup048_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46560) (left := 80) (right := 160)
    agreementGroup048_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46640) (left := 80) (right := 80)
    agreementGroup048_leaf07 agreementGroup048_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46800) (left := 80) (right := 160)
    agreementGroup048_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46880) (left := 80) (right := 80)
    agreementGroup048_leaf10 agreementGroup048_leaf11))))

end Elkies28.FinalProof
