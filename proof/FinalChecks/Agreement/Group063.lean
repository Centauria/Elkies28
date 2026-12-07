import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup063_leaf00 : FlatLead.scan pivotAgreementCheck 60480 80 = true := by
  decide +kernel

private theorem agreementGroup063_leaf01 : FlatLead.scan pivotAgreementCheck 60560 80 = true := by
  decide +kernel

private theorem agreementGroup063_leaf02 : FlatLead.scan pivotAgreementCheck 60640 80 = true := by
  decide +kernel

private theorem agreementGroup063_leaf03 : FlatLead.scan pivotAgreementCheck 60720 80 = true := by
  decide +kernel

private theorem agreementGroup063_leaf04 : FlatLead.scan pivotAgreementCheck 60800 80 = true := by
  decide +kernel

private theorem agreementGroup063_leaf05 : FlatLead.scan pivotAgreementCheck 60880 80 = true := by
  decide +kernel

private theorem agreementGroup063_leaf06 : FlatLead.scan pivotAgreementCheck 60960 80 = true := by
  decide +kernel

private theorem agreementGroup063_leaf07 : FlatLead.scan pivotAgreementCheck 61040 80 = true := by
  decide +kernel

private theorem agreementGroup063_leaf08 : FlatLead.scan pivotAgreementCheck 61120 80 = true := by
  decide +kernel

private theorem agreementGroup063_leaf09 : FlatLead.scan pivotAgreementCheck 61200 80 = true := by
  decide +kernel

private theorem agreementGroup063_leaf10 : FlatLead.scan pivotAgreementCheck 61280 80 = true := by
  decide +kernel

private theorem agreementGroup063_leaf11 : FlatLead.scan pivotAgreementCheck 61360 80 = true := by
  decide +kernel

theorem agreementGroup063 : FlatLead.scan pivotAgreementCheck 60480 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60480) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60480) (left := 80) (right := 160)
    agreementGroup063_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60560) (left := 80) (right := 80)
    agreementGroup063_leaf01 agreementGroup063_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60720) (left := 80) (right := 160)
    agreementGroup063_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60800) (left := 80) (right := 80)
    agreementGroup063_leaf04 agreementGroup063_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60960) (left := 80) (right := 160)
    agreementGroup063_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 61040) (left := 80) (right := 80)
    agreementGroup063_leaf07 agreementGroup063_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 61200) (left := 80) (right := 160)
    agreementGroup063_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 61280) (left := 80) (right := 80)
    agreementGroup063_leaf10 agreementGroup063_leaf11))))

end Elkies28.FinalProof
