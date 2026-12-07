import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup025_leaf00 : FlatLead.scan pivotAgreementCheck 24000 80 = true := by
  decide +kernel

private theorem agreementGroup025_leaf01 : FlatLead.scan pivotAgreementCheck 24080 80 = true := by
  decide +kernel

private theorem agreementGroup025_leaf02 : FlatLead.scan pivotAgreementCheck 24160 80 = true := by
  decide +kernel

private theorem agreementGroup025_leaf03 : FlatLead.scan pivotAgreementCheck 24240 80 = true := by
  decide +kernel

private theorem agreementGroup025_leaf04 : FlatLead.scan pivotAgreementCheck 24320 80 = true := by
  decide +kernel

private theorem agreementGroup025_leaf05 : FlatLead.scan pivotAgreementCheck 24400 80 = true := by
  decide +kernel

private theorem agreementGroup025_leaf06 : FlatLead.scan pivotAgreementCheck 24480 80 = true := by
  decide +kernel

private theorem agreementGroup025_leaf07 : FlatLead.scan pivotAgreementCheck 24560 80 = true := by
  decide +kernel

private theorem agreementGroup025_leaf08 : FlatLead.scan pivotAgreementCheck 24640 80 = true := by
  decide +kernel

private theorem agreementGroup025_leaf09 : FlatLead.scan pivotAgreementCheck 24720 80 = true := by
  decide +kernel

private theorem agreementGroup025_leaf10 : FlatLead.scan pivotAgreementCheck 24800 80 = true := by
  decide +kernel

private theorem agreementGroup025_leaf11 : FlatLead.scan pivotAgreementCheck 24880 80 = true := by
  decide +kernel

theorem agreementGroup025 : FlatLead.scan pivotAgreementCheck 24000 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24000) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24000) (left := 80) (right := 160)
    agreementGroup025_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24080) (left := 80) (right := 80)
    agreementGroup025_leaf01 agreementGroup025_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24240) (left := 80) (right := 160)
    agreementGroup025_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24320) (left := 80) (right := 80)
    agreementGroup025_leaf04 agreementGroup025_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24480) (left := 80) (right := 160)
    agreementGroup025_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24560) (left := 80) (right := 80)
    agreementGroup025_leaf07 agreementGroup025_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24720) (left := 80) (right := 160)
    agreementGroup025_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24800) (left := 80) (right := 80)
    agreementGroup025_leaf10 agreementGroup025_leaf11))))

end Elkies28.FinalProof
