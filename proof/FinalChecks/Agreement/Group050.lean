import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup050_leaf00 : FlatLead.scan pivotAgreementCheck 48000 80 = true := by
  decide +kernel

private theorem agreementGroup050_leaf01 : FlatLead.scan pivotAgreementCheck 48080 80 = true := by
  decide +kernel

private theorem agreementGroup050_leaf02 : FlatLead.scan pivotAgreementCheck 48160 80 = true := by
  decide +kernel

private theorem agreementGroup050_leaf03 : FlatLead.scan pivotAgreementCheck 48240 80 = true := by
  decide +kernel

private theorem agreementGroup050_leaf04 : FlatLead.scan pivotAgreementCheck 48320 80 = true := by
  decide +kernel

private theorem agreementGroup050_leaf05 : FlatLead.scan pivotAgreementCheck 48400 80 = true := by
  decide +kernel

private theorem agreementGroup050_leaf06 : FlatLead.scan pivotAgreementCheck 48480 80 = true := by
  decide +kernel

private theorem agreementGroup050_leaf07 : FlatLead.scan pivotAgreementCheck 48560 80 = true := by
  decide +kernel

private theorem agreementGroup050_leaf08 : FlatLead.scan pivotAgreementCheck 48640 80 = true := by
  decide +kernel

private theorem agreementGroup050_leaf09 : FlatLead.scan pivotAgreementCheck 48720 80 = true := by
  decide +kernel

private theorem agreementGroup050_leaf10 : FlatLead.scan pivotAgreementCheck 48800 80 = true := by
  decide +kernel

private theorem agreementGroup050_leaf11 : FlatLead.scan pivotAgreementCheck 48880 80 = true := by
  decide +kernel

theorem agreementGroup050 : FlatLead.scan pivotAgreementCheck 48000 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48000) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48000) (left := 80) (right := 160)
    agreementGroup050_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48080) (left := 80) (right := 80)
    agreementGroup050_leaf01 agreementGroup050_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48240) (left := 80) (right := 160)
    agreementGroup050_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48320) (left := 80) (right := 80)
    agreementGroup050_leaf04 agreementGroup050_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48480) (left := 80) (right := 160)
    agreementGroup050_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48560) (left := 80) (right := 80)
    agreementGroup050_leaf07 agreementGroup050_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48720) (left := 80) (right := 160)
    agreementGroup050_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48800) (left := 80) (right := 80)
    agreementGroup050_leaf10 agreementGroup050_leaf11))))

end Elkies28.FinalProof
