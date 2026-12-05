import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup084_leaf00 : FlatLead.scan pivotAgreementCheck 80640 80 = true := by
  decide +kernel

private theorem agreementGroup084_leaf01 : FlatLead.scan pivotAgreementCheck 80720 80 = true := by
  decide +kernel

private theorem agreementGroup084_leaf02 : FlatLead.scan pivotAgreementCheck 80800 80 = true := by
  decide +kernel

private theorem agreementGroup084_leaf03 : FlatLead.scan pivotAgreementCheck 80880 80 = true := by
  decide +kernel

private theorem agreementGroup084_leaf04 : FlatLead.scan pivotAgreementCheck 80960 80 = true := by
  decide +kernel

private theorem agreementGroup084_leaf05 : FlatLead.scan pivotAgreementCheck 81040 80 = true := by
  decide +kernel

private theorem agreementGroup084_leaf06 : FlatLead.scan pivotAgreementCheck 81120 80 = true := by
  decide +kernel

private theorem agreementGroup084_leaf07 : FlatLead.scan pivotAgreementCheck 81200 80 = true := by
  decide +kernel

private theorem agreementGroup084_leaf08 : FlatLead.scan pivotAgreementCheck 81280 80 = true := by
  decide +kernel

private theorem agreementGroup084_leaf09 : FlatLead.scan pivotAgreementCheck 81360 80 = true := by
  decide +kernel

private theorem agreementGroup084_leaf10 : FlatLead.scan pivotAgreementCheck 81440 80 = true := by
  decide +kernel

private theorem agreementGroup084_leaf11 : FlatLead.scan pivotAgreementCheck 81520 80 = true := by
  decide +kernel

theorem agreementGroup084 : FlatLead.scan pivotAgreementCheck 80640 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80640) (left := 80) (right := 160)
    agreementGroup084_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80720) (left := 80) (right := 80)
    agreementGroup084_leaf01 agreementGroup084_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80880) (left := 80) (right := 160)
    agreementGroup084_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80960) (left := 80) (right := 80)
    agreementGroup084_leaf04 agreementGroup084_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81120) (left := 80) (right := 160)
    agreementGroup084_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81200) (left := 80) (right := 80)
    agreementGroup084_leaf07 agreementGroup084_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81360) (left := 80) (right := 160)
    agreementGroup084_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81440) (left := 80) (right := 80)
    agreementGroup084_leaf10 agreementGroup084_leaf11))))

end Elkies28.FinalProof
