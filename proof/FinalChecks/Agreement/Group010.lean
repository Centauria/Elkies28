import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup010_leaf00 : FlatLead.scan pivotAgreementCheck 9600 80 = true := by
  decide +kernel

private theorem agreementGroup010_leaf01 : FlatLead.scan pivotAgreementCheck 9680 80 = true := by
  decide +kernel

private theorem agreementGroup010_leaf02 : FlatLead.scan pivotAgreementCheck 9760 80 = true := by
  decide +kernel

private theorem agreementGroup010_leaf03 : FlatLead.scan pivotAgreementCheck 9840 80 = true := by
  decide +kernel

private theorem agreementGroup010_leaf04 : FlatLead.scan pivotAgreementCheck 9920 80 = true := by
  decide +kernel

private theorem agreementGroup010_leaf05 : FlatLead.scan pivotAgreementCheck 10000 80 = true := by
  decide +kernel

private theorem agreementGroup010_leaf06 : FlatLead.scan pivotAgreementCheck 10080 80 = true := by
  decide +kernel

private theorem agreementGroup010_leaf07 : FlatLead.scan pivotAgreementCheck 10160 80 = true := by
  decide +kernel

private theorem agreementGroup010_leaf08 : FlatLead.scan pivotAgreementCheck 10240 80 = true := by
  decide +kernel

private theorem agreementGroup010_leaf09 : FlatLead.scan pivotAgreementCheck 10320 80 = true := by
  decide +kernel

private theorem agreementGroup010_leaf10 : FlatLead.scan pivotAgreementCheck 10400 80 = true := by
  decide +kernel

private theorem agreementGroup010_leaf11 : FlatLead.scan pivotAgreementCheck 10480 80 = true := by
  decide +kernel

theorem agreementGroup010 : FlatLead.scan pivotAgreementCheck 9600 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9600) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9600) (left := 80) (right := 160)
    agreementGroup010_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9680) (left := 80) (right := 80)
    agreementGroup010_leaf01 agreementGroup010_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9840) (left := 80) (right := 160)
    agreementGroup010_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9920) (left := 80) (right := 80)
    agreementGroup010_leaf04 agreementGroup010_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 10080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 10080) (left := 80) (right := 160)
    agreementGroup010_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 10160) (left := 80) (right := 80)
    agreementGroup010_leaf07 agreementGroup010_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 10320) (left := 80) (right := 160)
    agreementGroup010_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 10400) (left := 80) (right := 80)
    agreementGroup010_leaf10 agreementGroup010_leaf11))))

end Elkies28.FinalProof
