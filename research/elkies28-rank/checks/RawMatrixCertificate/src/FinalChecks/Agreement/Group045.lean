import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup045_leaf00 : FlatLead.scan pivotAgreementCheck 43200 80 = true := by
  decide +kernel

private theorem agreementGroup045_leaf01 : FlatLead.scan pivotAgreementCheck 43280 80 = true := by
  decide +kernel

private theorem agreementGroup045_leaf02 : FlatLead.scan pivotAgreementCheck 43360 80 = true := by
  decide +kernel

private theorem agreementGroup045_leaf03 : FlatLead.scan pivotAgreementCheck 43440 80 = true := by
  decide +kernel

private theorem agreementGroup045_leaf04 : FlatLead.scan pivotAgreementCheck 43520 80 = true := by
  decide +kernel

private theorem agreementGroup045_leaf05 : FlatLead.scan pivotAgreementCheck 43600 80 = true := by
  decide +kernel

private theorem agreementGroup045_leaf06 : FlatLead.scan pivotAgreementCheck 43680 80 = true := by
  decide +kernel

private theorem agreementGroup045_leaf07 : FlatLead.scan pivotAgreementCheck 43760 80 = true := by
  decide +kernel

private theorem agreementGroup045_leaf08 : FlatLead.scan pivotAgreementCheck 43840 80 = true := by
  decide +kernel

private theorem agreementGroup045_leaf09 : FlatLead.scan pivotAgreementCheck 43920 80 = true := by
  decide +kernel

private theorem agreementGroup045_leaf10 : FlatLead.scan pivotAgreementCheck 44000 80 = true := by
  decide +kernel

private theorem agreementGroup045_leaf11 : FlatLead.scan pivotAgreementCheck 44080 80 = true := by
  decide +kernel

theorem agreementGroup045 : FlatLead.scan pivotAgreementCheck 43200 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43200) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43200) (left := 80) (right := 160)
    agreementGroup045_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43280) (left := 80) (right := 80)
    agreementGroup045_leaf01 agreementGroup045_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43440) (left := 80) (right := 160)
    agreementGroup045_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43520) (left := 80) (right := 80)
    agreementGroup045_leaf04 agreementGroup045_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43680) (left := 80) (right := 160)
    agreementGroup045_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43760) (left := 80) (right := 80)
    agreementGroup045_leaf07 agreementGroup045_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43920) (left := 80) (right := 160)
    agreementGroup045_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44000) (left := 80) (right := 80)
    agreementGroup045_leaf10 agreementGroup045_leaf11))))

end Elkies28.FinalProof
