import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup011_leaf00 : FlatLead.scan pivotAgreementCheck 10560 80 = true := by
  decide +kernel

private theorem agreementGroup011_leaf01 : FlatLead.scan pivotAgreementCheck 10640 80 = true := by
  decide +kernel

private theorem agreementGroup011_leaf02 : FlatLead.scan pivotAgreementCheck 10720 80 = true := by
  decide +kernel

private theorem agreementGroup011_leaf03 : FlatLead.scan pivotAgreementCheck 10800 80 = true := by
  decide +kernel

private theorem agreementGroup011_leaf04 : FlatLead.scan pivotAgreementCheck 10880 80 = true := by
  decide +kernel

private theorem agreementGroup011_leaf05 : FlatLead.scan pivotAgreementCheck 10960 80 = true := by
  decide +kernel

private theorem agreementGroup011_leaf06 : FlatLead.scan pivotAgreementCheck 11040 80 = true := by
  decide +kernel

private theorem agreementGroup011_leaf07 : FlatLead.scan pivotAgreementCheck 11120 80 = true := by
  decide +kernel

private theorem agreementGroup011_leaf08 : FlatLead.scan pivotAgreementCheck 11200 80 = true := by
  decide +kernel

private theorem agreementGroup011_leaf09 : FlatLead.scan pivotAgreementCheck 11280 80 = true := by
  decide +kernel

private theorem agreementGroup011_leaf10 : FlatLead.scan pivotAgreementCheck 11360 80 = true := by
  decide +kernel

private theorem agreementGroup011_leaf11 : FlatLead.scan pivotAgreementCheck 11440 80 = true := by
  decide +kernel

theorem agreementGroup011 : FlatLead.scan pivotAgreementCheck 10560 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 10560) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 10560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 10560) (left := 80) (right := 160)
    agreementGroup011_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 10640) (left := 80) (right := 80)
    agreementGroup011_leaf01 agreementGroup011_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 10800) (left := 80) (right := 160)
    agreementGroup011_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 10880) (left := 80) (right := 80)
    agreementGroup011_leaf04 agreementGroup011_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11040) (left := 80) (right := 160)
    agreementGroup011_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11120) (left := 80) (right := 80)
    agreementGroup011_leaf07 agreementGroup011_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11280) (left := 80) (right := 160)
    agreementGroup011_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11360) (left := 80) (right := 80)
    agreementGroup011_leaf10 agreementGroup011_leaf11))))

end Elkies28.FinalProof
