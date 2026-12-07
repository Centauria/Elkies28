import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup037_leaf00 : FlatLead.scan pivotAgreementCheck 35520 80 = true := by
  decide +kernel

private theorem agreementGroup037_leaf01 : FlatLead.scan pivotAgreementCheck 35600 80 = true := by
  decide +kernel

private theorem agreementGroup037_leaf02 : FlatLead.scan pivotAgreementCheck 35680 80 = true := by
  decide +kernel

private theorem agreementGroup037_leaf03 : FlatLead.scan pivotAgreementCheck 35760 80 = true := by
  decide +kernel

private theorem agreementGroup037_leaf04 : FlatLead.scan pivotAgreementCheck 35840 80 = true := by
  decide +kernel

private theorem agreementGroup037_leaf05 : FlatLead.scan pivotAgreementCheck 35920 80 = true := by
  decide +kernel

private theorem agreementGroup037_leaf06 : FlatLead.scan pivotAgreementCheck 36000 80 = true := by
  decide +kernel

private theorem agreementGroup037_leaf07 : FlatLead.scan pivotAgreementCheck 36080 80 = true := by
  decide +kernel

private theorem agreementGroup037_leaf08 : FlatLead.scan pivotAgreementCheck 36160 80 = true := by
  decide +kernel

private theorem agreementGroup037_leaf09 : FlatLead.scan pivotAgreementCheck 36240 80 = true := by
  decide +kernel

private theorem agreementGroup037_leaf10 : FlatLead.scan pivotAgreementCheck 36320 80 = true := by
  decide +kernel

private theorem agreementGroup037_leaf11 : FlatLead.scan pivotAgreementCheck 36400 80 = true := by
  decide +kernel

theorem agreementGroup037 : FlatLead.scan pivotAgreementCheck 35520 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35520) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35520) (left := 80) (right := 160)
    agreementGroup037_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35600) (left := 80) (right := 80)
    agreementGroup037_leaf01 agreementGroup037_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35760) (left := 80) (right := 160)
    agreementGroup037_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35840) (left := 80) (right := 80)
    agreementGroup037_leaf04 agreementGroup037_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36000) (left := 80) (right := 160)
    agreementGroup037_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36080) (left := 80) (right := 80)
    agreementGroup037_leaf07 agreementGroup037_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36240) (left := 80) (right := 160)
    agreementGroup037_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36320) (left := 80) (right := 80)
    agreementGroup037_leaf10 agreementGroup037_leaf11))))

end Elkies28.FinalProof
