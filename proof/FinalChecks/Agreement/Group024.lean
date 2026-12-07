import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup024_leaf00 : FlatLead.scan pivotAgreementCheck 23040 80 = true := by
  decide +kernel

private theorem agreementGroup024_leaf01 : FlatLead.scan pivotAgreementCheck 23120 80 = true := by
  decide +kernel

private theorem agreementGroup024_leaf02 : FlatLead.scan pivotAgreementCheck 23200 80 = true := by
  decide +kernel

private theorem agreementGroup024_leaf03 : FlatLead.scan pivotAgreementCheck 23280 80 = true := by
  decide +kernel

private theorem agreementGroup024_leaf04 : FlatLead.scan pivotAgreementCheck 23360 80 = true := by
  decide +kernel

private theorem agreementGroup024_leaf05 : FlatLead.scan pivotAgreementCheck 23440 80 = true := by
  decide +kernel

private theorem agreementGroup024_leaf06 : FlatLead.scan pivotAgreementCheck 23520 80 = true := by
  decide +kernel

private theorem agreementGroup024_leaf07 : FlatLead.scan pivotAgreementCheck 23600 80 = true := by
  decide +kernel

private theorem agreementGroup024_leaf08 : FlatLead.scan pivotAgreementCheck 23680 80 = true := by
  decide +kernel

private theorem agreementGroup024_leaf09 : FlatLead.scan pivotAgreementCheck 23760 80 = true := by
  decide +kernel

private theorem agreementGroup024_leaf10 : FlatLead.scan pivotAgreementCheck 23840 80 = true := by
  decide +kernel

private theorem agreementGroup024_leaf11 : FlatLead.scan pivotAgreementCheck 23920 80 = true := by
  decide +kernel

theorem agreementGroup024 : FlatLead.scan pivotAgreementCheck 23040 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23040) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23040) (left := 80) (right := 160)
    agreementGroup024_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23120) (left := 80) (right := 80)
    agreementGroup024_leaf01 agreementGroup024_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23280) (left := 80) (right := 160)
    agreementGroup024_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23360) (left := 80) (right := 80)
    agreementGroup024_leaf04 agreementGroup024_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23520) (left := 80) (right := 160)
    agreementGroup024_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23600) (left := 80) (right := 80)
    agreementGroup024_leaf07 agreementGroup024_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23760) (left := 80) (right := 160)
    agreementGroup024_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23840) (left := 80) (right := 80)
    agreementGroup024_leaf10 agreementGroup024_leaf11))))

end Elkies28.FinalProof
