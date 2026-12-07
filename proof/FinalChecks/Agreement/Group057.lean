import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup057_leaf00 : FlatLead.scan pivotAgreementCheck 54720 80 = true := by
  decide +kernel

private theorem agreementGroup057_leaf01 : FlatLead.scan pivotAgreementCheck 54800 80 = true := by
  decide +kernel

private theorem agreementGroup057_leaf02 : FlatLead.scan pivotAgreementCheck 54880 80 = true := by
  decide +kernel

private theorem agreementGroup057_leaf03 : FlatLead.scan pivotAgreementCheck 54960 80 = true := by
  decide +kernel

private theorem agreementGroup057_leaf04 : FlatLead.scan pivotAgreementCheck 55040 80 = true := by
  decide +kernel

private theorem agreementGroup057_leaf05 : FlatLead.scan pivotAgreementCheck 55120 80 = true := by
  decide +kernel

private theorem agreementGroup057_leaf06 : FlatLead.scan pivotAgreementCheck 55200 80 = true := by
  decide +kernel

private theorem agreementGroup057_leaf07 : FlatLead.scan pivotAgreementCheck 55280 80 = true := by
  decide +kernel

private theorem agreementGroup057_leaf08 : FlatLead.scan pivotAgreementCheck 55360 80 = true := by
  decide +kernel

private theorem agreementGroup057_leaf09 : FlatLead.scan pivotAgreementCheck 55440 80 = true := by
  decide +kernel

private theorem agreementGroup057_leaf10 : FlatLead.scan pivotAgreementCheck 55520 80 = true := by
  decide +kernel

private theorem agreementGroup057_leaf11 : FlatLead.scan pivotAgreementCheck 55600 80 = true := by
  decide +kernel

theorem agreementGroup057 : FlatLead.scan pivotAgreementCheck 54720 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54720) (left := 80) (right := 160)
    agreementGroup057_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54800) (left := 80) (right := 80)
    agreementGroup057_leaf01 agreementGroup057_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54960) (left := 80) (right := 160)
    agreementGroup057_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 55040) (left := 80) (right := 80)
    agreementGroup057_leaf04 agreementGroup057_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 55200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 55200) (left := 80) (right := 160)
    agreementGroup057_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 55280) (left := 80) (right := 80)
    agreementGroup057_leaf07 agreementGroup057_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 55440) (left := 80) (right := 160)
    agreementGroup057_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 55520) (left := 80) (right := 80)
    agreementGroup057_leaf10 agreementGroup057_leaf11))))

end Elkies28.FinalProof
