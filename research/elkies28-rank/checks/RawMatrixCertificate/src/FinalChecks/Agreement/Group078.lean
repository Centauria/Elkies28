import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup078_leaf00 : FlatLead.scan pivotAgreementCheck 74880 80 = true := by
  decide +kernel

private theorem agreementGroup078_leaf01 : FlatLead.scan pivotAgreementCheck 74960 80 = true := by
  decide +kernel

private theorem agreementGroup078_leaf02 : FlatLead.scan pivotAgreementCheck 75040 80 = true := by
  decide +kernel

private theorem agreementGroup078_leaf03 : FlatLead.scan pivotAgreementCheck 75120 80 = true := by
  decide +kernel

private theorem agreementGroup078_leaf04 : FlatLead.scan pivotAgreementCheck 75200 80 = true := by
  decide +kernel

private theorem agreementGroup078_leaf05 : FlatLead.scan pivotAgreementCheck 75280 80 = true := by
  decide +kernel

private theorem agreementGroup078_leaf06 : FlatLead.scan pivotAgreementCheck 75360 80 = true := by
  decide +kernel

private theorem agreementGroup078_leaf07 : FlatLead.scan pivotAgreementCheck 75440 80 = true := by
  decide +kernel

private theorem agreementGroup078_leaf08 : FlatLead.scan pivotAgreementCheck 75520 80 = true := by
  decide +kernel

private theorem agreementGroup078_leaf09 : FlatLead.scan pivotAgreementCheck 75600 80 = true := by
  decide +kernel

private theorem agreementGroup078_leaf10 : FlatLead.scan pivotAgreementCheck 75680 80 = true := by
  decide +kernel

private theorem agreementGroup078_leaf11 : FlatLead.scan pivotAgreementCheck 75760 80 = true := by
  decide +kernel

theorem agreementGroup078 : FlatLead.scan pivotAgreementCheck 74880 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74880) (left := 80) (right := 160)
    agreementGroup078_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74960) (left := 80) (right := 80)
    agreementGroup078_leaf01 agreementGroup078_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75120) (left := 80) (right := 160)
    agreementGroup078_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75200) (left := 80) (right := 80)
    agreementGroup078_leaf04 agreementGroup078_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75360) (left := 80) (right := 160)
    agreementGroup078_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75440) (left := 80) (right := 80)
    agreementGroup078_leaf07 agreementGroup078_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75600) (left := 80) (right := 160)
    agreementGroup078_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75680) (left := 80) (right := 80)
    agreementGroup078_leaf10 agreementGroup078_leaf11))))

end Elkies28.FinalProof
