import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup066_leaf00 : FlatLead.scan pivotAgreementCheck 63360 80 = true := by
  decide +kernel

private theorem agreementGroup066_leaf01 : FlatLead.scan pivotAgreementCheck 63440 80 = true := by
  decide +kernel

private theorem agreementGroup066_leaf02 : FlatLead.scan pivotAgreementCheck 63520 80 = true := by
  decide +kernel

private theorem agreementGroup066_leaf03 : FlatLead.scan pivotAgreementCheck 63600 80 = true := by
  decide +kernel

private theorem agreementGroup066_leaf04 : FlatLead.scan pivotAgreementCheck 63680 80 = true := by
  decide +kernel

private theorem agreementGroup066_leaf05 : FlatLead.scan pivotAgreementCheck 63760 80 = true := by
  decide +kernel

private theorem agreementGroup066_leaf06 : FlatLead.scan pivotAgreementCheck 63840 80 = true := by
  decide +kernel

private theorem agreementGroup066_leaf07 : FlatLead.scan pivotAgreementCheck 63920 80 = true := by
  decide +kernel

private theorem agreementGroup066_leaf08 : FlatLead.scan pivotAgreementCheck 64000 80 = true := by
  decide +kernel

private theorem agreementGroup066_leaf09 : FlatLead.scan pivotAgreementCheck 64080 80 = true := by
  decide +kernel

private theorem agreementGroup066_leaf10 : FlatLead.scan pivotAgreementCheck 64160 80 = true := by
  decide +kernel

private theorem agreementGroup066_leaf11 : FlatLead.scan pivotAgreementCheck 64240 80 = true := by
  decide +kernel

theorem agreementGroup066 : FlatLead.scan pivotAgreementCheck 63360 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 63360) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 63360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 63360) (left := 80) (right := 160)
    agreementGroup066_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 63440) (left := 80) (right := 80)
    agreementGroup066_leaf01 agreementGroup066_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 63600) (left := 80) (right := 160)
    agreementGroup066_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 63680) (left := 80) (right := 80)
    agreementGroup066_leaf04 agreementGroup066_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 63840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 63840) (left := 80) (right := 160)
    agreementGroup066_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 63920) (left := 80) (right := 80)
    agreementGroup066_leaf07 agreementGroup066_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64080) (left := 80) (right := 160)
    agreementGroup066_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64160) (left := 80) (right := 80)
    agreementGroup066_leaf10 agreementGroup066_leaf11))))

end Elkies28.FinalProof
