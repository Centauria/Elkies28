import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup030_leaf00 : FlatLead.scan pivotAgreementCheck 28800 80 = true := by
  decide +kernel

private theorem agreementGroup030_leaf01 : FlatLead.scan pivotAgreementCheck 28880 80 = true := by
  decide +kernel

private theorem agreementGroup030_leaf02 : FlatLead.scan pivotAgreementCheck 28960 80 = true := by
  decide +kernel

private theorem agreementGroup030_leaf03 : FlatLead.scan pivotAgreementCheck 29040 80 = true := by
  decide +kernel

private theorem agreementGroup030_leaf04 : FlatLead.scan pivotAgreementCheck 29120 80 = true := by
  decide +kernel

private theorem agreementGroup030_leaf05 : FlatLead.scan pivotAgreementCheck 29200 80 = true := by
  decide +kernel

private theorem agreementGroup030_leaf06 : FlatLead.scan pivotAgreementCheck 29280 80 = true := by
  decide +kernel

private theorem agreementGroup030_leaf07 : FlatLead.scan pivotAgreementCheck 29360 80 = true := by
  decide +kernel

private theorem agreementGroup030_leaf08 : FlatLead.scan pivotAgreementCheck 29440 80 = true := by
  decide +kernel

private theorem agreementGroup030_leaf09 : FlatLead.scan pivotAgreementCheck 29520 80 = true := by
  decide +kernel

private theorem agreementGroup030_leaf10 : FlatLead.scan pivotAgreementCheck 29600 80 = true := by
  decide +kernel

private theorem agreementGroup030_leaf11 : FlatLead.scan pivotAgreementCheck 29680 80 = true := by
  decide +kernel

theorem agreementGroup030 : FlatLead.scan pivotAgreementCheck 28800 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28800) (left := 80) (right := 160)
    agreementGroup030_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28880) (left := 80) (right := 80)
    agreementGroup030_leaf01 agreementGroup030_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 29040) (left := 80) (right := 160)
    agreementGroup030_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 29120) (left := 80) (right := 80)
    agreementGroup030_leaf04 agreementGroup030_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 29280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 29280) (left := 80) (right := 160)
    agreementGroup030_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 29360) (left := 80) (right := 80)
    agreementGroup030_leaf07 agreementGroup030_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 29520) (left := 80) (right := 160)
    agreementGroup030_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 29600) (left := 80) (right := 80)
    agreementGroup030_leaf10 agreementGroup030_leaf11))))

end Elkies28.FinalProof
