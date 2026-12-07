import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup067_leaf00 : FlatLead.scan pivotAgreementCheck 64320 80 = true := by
  decide +kernel

private theorem agreementGroup067_leaf01 : FlatLead.scan pivotAgreementCheck 64400 80 = true := by
  decide +kernel

private theorem agreementGroup067_leaf02 : FlatLead.scan pivotAgreementCheck 64480 80 = true := by
  decide +kernel

private theorem agreementGroup067_leaf03 : FlatLead.scan pivotAgreementCheck 64560 80 = true := by
  decide +kernel

private theorem agreementGroup067_leaf04 : FlatLead.scan pivotAgreementCheck 64640 80 = true := by
  decide +kernel

private theorem agreementGroup067_leaf05 : FlatLead.scan pivotAgreementCheck 64720 80 = true := by
  decide +kernel

private theorem agreementGroup067_leaf06 : FlatLead.scan pivotAgreementCheck 64800 80 = true := by
  decide +kernel

private theorem agreementGroup067_leaf07 : FlatLead.scan pivotAgreementCheck 64880 80 = true := by
  decide +kernel

private theorem agreementGroup067_leaf08 : FlatLead.scan pivotAgreementCheck 64960 80 = true := by
  decide +kernel

private theorem agreementGroup067_leaf09 : FlatLead.scan pivotAgreementCheck 65040 80 = true := by
  decide +kernel

private theorem agreementGroup067_leaf10 : FlatLead.scan pivotAgreementCheck 65120 80 = true := by
  decide +kernel

private theorem agreementGroup067_leaf11 : FlatLead.scan pivotAgreementCheck 65200 80 = true := by
  decide +kernel

theorem agreementGroup067 : FlatLead.scan pivotAgreementCheck 64320 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64320) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64320) (left := 80) (right := 160)
    agreementGroup067_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64400) (left := 80) (right := 80)
    agreementGroup067_leaf01 agreementGroup067_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64560) (left := 80) (right := 160)
    agreementGroup067_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64640) (left := 80) (right := 80)
    agreementGroup067_leaf04 agreementGroup067_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64800) (left := 80) (right := 160)
    agreementGroup067_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64880) (left := 80) (right := 80)
    agreementGroup067_leaf07 agreementGroup067_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65040) (left := 80) (right := 160)
    agreementGroup067_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65120) (left := 80) (right := 80)
    agreementGroup067_leaf10 agreementGroup067_leaf11))))

end Elkies28.FinalProof
