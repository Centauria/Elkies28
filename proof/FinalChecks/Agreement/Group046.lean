import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup046_leaf00 : FlatLead.scan pivotAgreementCheck 44160 80 = true := by
  decide +kernel

private theorem agreementGroup046_leaf01 : FlatLead.scan pivotAgreementCheck 44240 80 = true := by
  decide +kernel

private theorem agreementGroup046_leaf02 : FlatLead.scan pivotAgreementCheck 44320 80 = true := by
  decide +kernel

private theorem agreementGroup046_leaf03 : FlatLead.scan pivotAgreementCheck 44400 80 = true := by
  decide +kernel

private theorem agreementGroup046_leaf04 : FlatLead.scan pivotAgreementCheck 44480 80 = true := by
  decide +kernel

private theorem agreementGroup046_leaf05 : FlatLead.scan pivotAgreementCheck 44560 80 = true := by
  decide +kernel

private theorem agreementGroup046_leaf06 : FlatLead.scan pivotAgreementCheck 44640 80 = true := by
  decide +kernel

private theorem agreementGroup046_leaf07 : FlatLead.scan pivotAgreementCheck 44720 80 = true := by
  decide +kernel

private theorem agreementGroup046_leaf08 : FlatLead.scan pivotAgreementCheck 44800 80 = true := by
  decide +kernel

private theorem agreementGroup046_leaf09 : FlatLead.scan pivotAgreementCheck 44880 80 = true := by
  decide +kernel

private theorem agreementGroup046_leaf10 : FlatLead.scan pivotAgreementCheck 44960 80 = true := by
  decide +kernel

private theorem agreementGroup046_leaf11 : FlatLead.scan pivotAgreementCheck 45040 80 = true := by
  decide +kernel

theorem agreementGroup046 : FlatLead.scan pivotAgreementCheck 44160 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44160) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44160) (left := 80) (right := 160)
    agreementGroup046_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44240) (left := 80) (right := 80)
    agreementGroup046_leaf01 agreementGroup046_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44400) (left := 80) (right := 160)
    agreementGroup046_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44480) (left := 80) (right := 80)
    agreementGroup046_leaf04 agreementGroup046_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44640) (left := 80) (right := 160)
    agreementGroup046_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44720) (left := 80) (right := 80)
    agreementGroup046_leaf07 agreementGroup046_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44880) (left := 80) (right := 160)
    agreementGroup046_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44960) (left := 80) (right := 80)
    agreementGroup046_leaf10 agreementGroup046_leaf11))))

end Elkies28.FinalProof
