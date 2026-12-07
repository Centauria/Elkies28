import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup041_leaf00 : FlatLead.scan pivotAgreementCheck 39360 80 = true := by
  decide +kernel

private theorem agreementGroup041_leaf01 : FlatLead.scan pivotAgreementCheck 39440 80 = true := by
  decide +kernel

private theorem agreementGroup041_leaf02 : FlatLead.scan pivotAgreementCheck 39520 80 = true := by
  decide +kernel

private theorem agreementGroup041_leaf03 : FlatLead.scan pivotAgreementCheck 39600 80 = true := by
  decide +kernel

private theorem agreementGroup041_leaf04 : FlatLead.scan pivotAgreementCheck 39680 80 = true := by
  decide +kernel

private theorem agreementGroup041_leaf05 : FlatLead.scan pivotAgreementCheck 39760 80 = true := by
  decide +kernel

private theorem agreementGroup041_leaf06 : FlatLead.scan pivotAgreementCheck 39840 80 = true := by
  decide +kernel

private theorem agreementGroup041_leaf07 : FlatLead.scan pivotAgreementCheck 39920 80 = true := by
  decide +kernel

private theorem agreementGroup041_leaf08 : FlatLead.scan pivotAgreementCheck 40000 80 = true := by
  decide +kernel

private theorem agreementGroup041_leaf09 : FlatLead.scan pivotAgreementCheck 40080 80 = true := by
  decide +kernel

private theorem agreementGroup041_leaf10 : FlatLead.scan pivotAgreementCheck 40160 80 = true := by
  decide +kernel

private theorem agreementGroup041_leaf11 : FlatLead.scan pivotAgreementCheck 40240 80 = true := by
  decide +kernel

theorem agreementGroup041 : FlatLead.scan pivotAgreementCheck 39360 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39360) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39360) (left := 80) (right := 160)
    agreementGroup041_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39440) (left := 80) (right := 80)
    agreementGroup041_leaf01 agreementGroup041_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39600) (left := 80) (right := 160)
    agreementGroup041_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39680) (left := 80) (right := 80)
    agreementGroup041_leaf04 agreementGroup041_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39840) (left := 80) (right := 160)
    agreementGroup041_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39920) (left := 80) (right := 80)
    agreementGroup041_leaf07 agreementGroup041_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 40080) (left := 80) (right := 160)
    agreementGroup041_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 40160) (left := 80) (right := 80)
    agreementGroup041_leaf10 agreementGroup041_leaf11))))

end Elkies28.FinalProof
