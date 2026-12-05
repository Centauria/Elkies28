import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup049_leaf00 : FlatLead.scan pivotAgreementCheck 47040 80 = true := by
  decide +kernel

private theorem agreementGroup049_leaf01 : FlatLead.scan pivotAgreementCheck 47120 80 = true := by
  decide +kernel

private theorem agreementGroup049_leaf02 : FlatLead.scan pivotAgreementCheck 47200 80 = true := by
  decide +kernel

private theorem agreementGroup049_leaf03 : FlatLead.scan pivotAgreementCheck 47280 80 = true := by
  decide +kernel

private theorem agreementGroup049_leaf04 : FlatLead.scan pivotAgreementCheck 47360 80 = true := by
  decide +kernel

private theorem agreementGroup049_leaf05 : FlatLead.scan pivotAgreementCheck 47440 80 = true := by
  decide +kernel

private theorem agreementGroup049_leaf06 : FlatLead.scan pivotAgreementCheck 47520 80 = true := by
  decide +kernel

private theorem agreementGroup049_leaf07 : FlatLead.scan pivotAgreementCheck 47600 80 = true := by
  decide +kernel

private theorem agreementGroup049_leaf08 : FlatLead.scan pivotAgreementCheck 47680 80 = true := by
  decide +kernel

private theorem agreementGroup049_leaf09 : FlatLead.scan pivotAgreementCheck 47760 80 = true := by
  decide +kernel

private theorem agreementGroup049_leaf10 : FlatLead.scan pivotAgreementCheck 47840 80 = true := by
  decide +kernel

private theorem agreementGroup049_leaf11 : FlatLead.scan pivotAgreementCheck 47920 80 = true := by
  decide +kernel

theorem agreementGroup049 : FlatLead.scan pivotAgreementCheck 47040 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47040) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47040) (left := 80) (right := 160)
    agreementGroup049_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47120) (left := 80) (right := 80)
    agreementGroup049_leaf01 agreementGroup049_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47280) (left := 80) (right := 160)
    agreementGroup049_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47360) (left := 80) (right := 80)
    agreementGroup049_leaf04 agreementGroup049_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47520) (left := 80) (right := 160)
    agreementGroup049_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47600) (left := 80) (right := 80)
    agreementGroup049_leaf07 agreementGroup049_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47760) (left := 80) (right := 160)
    agreementGroup049_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47840) (left := 80) (right := 80)
    agreementGroup049_leaf10 agreementGroup049_leaf11))))

end Elkies28.FinalProof
