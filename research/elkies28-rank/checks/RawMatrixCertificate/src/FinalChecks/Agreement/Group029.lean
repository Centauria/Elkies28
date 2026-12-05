import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup029_leaf00 : FlatLead.scan pivotAgreementCheck 27840 80 = true := by
  decide +kernel

private theorem agreementGroup029_leaf01 : FlatLead.scan pivotAgreementCheck 27920 80 = true := by
  decide +kernel

private theorem agreementGroup029_leaf02 : FlatLead.scan pivotAgreementCheck 28000 80 = true := by
  decide +kernel

private theorem agreementGroup029_leaf03 : FlatLead.scan pivotAgreementCheck 28080 80 = true := by
  decide +kernel

private theorem agreementGroup029_leaf04 : FlatLead.scan pivotAgreementCheck 28160 80 = true := by
  decide +kernel

private theorem agreementGroup029_leaf05 : FlatLead.scan pivotAgreementCheck 28240 80 = true := by
  decide +kernel

private theorem agreementGroup029_leaf06 : FlatLead.scan pivotAgreementCheck 28320 80 = true := by
  decide +kernel

private theorem agreementGroup029_leaf07 : FlatLead.scan pivotAgreementCheck 28400 80 = true := by
  decide +kernel

private theorem agreementGroup029_leaf08 : FlatLead.scan pivotAgreementCheck 28480 80 = true := by
  decide +kernel

private theorem agreementGroup029_leaf09 : FlatLead.scan pivotAgreementCheck 28560 80 = true := by
  decide +kernel

private theorem agreementGroup029_leaf10 : FlatLead.scan pivotAgreementCheck 28640 80 = true := by
  decide +kernel

private theorem agreementGroup029_leaf11 : FlatLead.scan pivotAgreementCheck 28720 80 = true := by
  decide +kernel

theorem agreementGroup029 : FlatLead.scan pivotAgreementCheck 27840 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27840) (left := 80) (right := 160)
    agreementGroup029_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27920) (left := 80) (right := 80)
    agreementGroup029_leaf01 agreementGroup029_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28080) (left := 80) (right := 160)
    agreementGroup029_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28160) (left := 80) (right := 80)
    agreementGroup029_leaf04 agreementGroup029_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28320) (left := 80) (right := 160)
    agreementGroup029_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28400) (left := 80) (right := 80)
    agreementGroup029_leaf07 agreementGroup029_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28560) (left := 80) (right := 160)
    agreementGroup029_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28640) (left := 80) (right := 80)
    agreementGroup029_leaf10 agreementGroup029_leaf11))))

end Elkies28.FinalProof
