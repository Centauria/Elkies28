import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup077_leaf00 : FlatLead.scan pivotAgreementCheck 73920 80 = true := by
  decide +kernel

private theorem agreementGroup077_leaf01 : FlatLead.scan pivotAgreementCheck 74000 80 = true := by
  decide +kernel

private theorem agreementGroup077_leaf02 : FlatLead.scan pivotAgreementCheck 74080 80 = true := by
  decide +kernel

private theorem agreementGroup077_leaf03 : FlatLead.scan pivotAgreementCheck 74160 80 = true := by
  decide +kernel

private theorem agreementGroup077_leaf04 : FlatLead.scan pivotAgreementCheck 74240 80 = true := by
  decide +kernel

private theorem agreementGroup077_leaf05 : FlatLead.scan pivotAgreementCheck 74320 80 = true := by
  decide +kernel

private theorem agreementGroup077_leaf06 : FlatLead.scan pivotAgreementCheck 74400 80 = true := by
  decide +kernel

private theorem agreementGroup077_leaf07 : FlatLead.scan pivotAgreementCheck 74480 80 = true := by
  decide +kernel

private theorem agreementGroup077_leaf08 : FlatLead.scan pivotAgreementCheck 74560 80 = true := by
  decide +kernel

private theorem agreementGroup077_leaf09 : FlatLead.scan pivotAgreementCheck 74640 80 = true := by
  decide +kernel

private theorem agreementGroup077_leaf10 : FlatLead.scan pivotAgreementCheck 74720 80 = true := by
  decide +kernel

private theorem agreementGroup077_leaf11 : FlatLead.scan pivotAgreementCheck 74800 80 = true := by
  decide +kernel

theorem agreementGroup077 : FlatLead.scan pivotAgreementCheck 73920 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 73920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 73920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 73920) (left := 80) (right := 160)
    agreementGroup077_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74000) (left := 80) (right := 80)
    agreementGroup077_leaf01 agreementGroup077_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74160) (left := 80) (right := 160)
    agreementGroup077_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74240) (left := 80) (right := 80)
    agreementGroup077_leaf04 agreementGroup077_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74400) (left := 80) (right := 160)
    agreementGroup077_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74480) (left := 80) (right := 80)
    agreementGroup077_leaf07 agreementGroup077_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74640) (left := 80) (right := 160)
    agreementGroup077_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74720) (left := 80) (right := 80)
    agreementGroup077_leaf10 agreementGroup077_leaf11))))

end Elkies28.FinalProof
