import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup017_leaf00 : FlatLead.scan pivotAgreementCheck 16320 80 = true := by
  decide +kernel

private theorem agreementGroup017_leaf01 : FlatLead.scan pivotAgreementCheck 16400 80 = true := by
  decide +kernel

private theorem agreementGroup017_leaf02 : FlatLead.scan pivotAgreementCheck 16480 80 = true := by
  decide +kernel

private theorem agreementGroup017_leaf03 : FlatLead.scan pivotAgreementCheck 16560 80 = true := by
  decide +kernel

private theorem agreementGroup017_leaf04 : FlatLead.scan pivotAgreementCheck 16640 80 = true := by
  decide +kernel

private theorem agreementGroup017_leaf05 : FlatLead.scan pivotAgreementCheck 16720 80 = true := by
  decide +kernel

private theorem agreementGroup017_leaf06 : FlatLead.scan pivotAgreementCheck 16800 80 = true := by
  decide +kernel

private theorem agreementGroup017_leaf07 : FlatLead.scan pivotAgreementCheck 16880 80 = true := by
  decide +kernel

private theorem agreementGroup017_leaf08 : FlatLead.scan pivotAgreementCheck 16960 80 = true := by
  decide +kernel

private theorem agreementGroup017_leaf09 : FlatLead.scan pivotAgreementCheck 17040 80 = true := by
  decide +kernel

private theorem agreementGroup017_leaf10 : FlatLead.scan pivotAgreementCheck 17120 80 = true := by
  decide +kernel

private theorem agreementGroup017_leaf11 : FlatLead.scan pivotAgreementCheck 17200 80 = true := by
  decide +kernel

theorem agreementGroup017 : FlatLead.scan pivotAgreementCheck 16320 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 16320) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 16320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 16320) (left := 80) (right := 160)
    agreementGroup017_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 16400) (left := 80) (right := 80)
    agreementGroup017_leaf01 agreementGroup017_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 16560) (left := 80) (right := 160)
    agreementGroup017_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 16640) (left := 80) (right := 80)
    agreementGroup017_leaf04 agreementGroup017_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 16800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 16800) (left := 80) (right := 160)
    agreementGroup017_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 16880) (left := 80) (right := 80)
    agreementGroup017_leaf07 agreementGroup017_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17040) (left := 80) (right := 160)
    agreementGroup017_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17120) (left := 80) (right := 80)
    agreementGroup017_leaf10 agreementGroup017_leaf11))))

end Elkies28.FinalProof
