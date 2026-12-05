import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup016_leaf00 : FlatLead.scan pivotAgreementCheck 15360 80 = true := by
  decide +kernel

private theorem agreementGroup016_leaf01 : FlatLead.scan pivotAgreementCheck 15440 80 = true := by
  decide +kernel

private theorem agreementGroup016_leaf02 : FlatLead.scan pivotAgreementCheck 15520 80 = true := by
  decide +kernel

private theorem agreementGroup016_leaf03 : FlatLead.scan pivotAgreementCheck 15600 80 = true := by
  decide +kernel

private theorem agreementGroup016_leaf04 : FlatLead.scan pivotAgreementCheck 15680 80 = true := by
  decide +kernel

private theorem agreementGroup016_leaf05 : FlatLead.scan pivotAgreementCheck 15760 80 = true := by
  decide +kernel

private theorem agreementGroup016_leaf06 : FlatLead.scan pivotAgreementCheck 15840 80 = true := by
  decide +kernel

private theorem agreementGroup016_leaf07 : FlatLead.scan pivotAgreementCheck 15920 80 = true := by
  decide +kernel

private theorem agreementGroup016_leaf08 : FlatLead.scan pivotAgreementCheck 16000 80 = true := by
  decide +kernel

private theorem agreementGroup016_leaf09 : FlatLead.scan pivotAgreementCheck 16080 80 = true := by
  decide +kernel

private theorem agreementGroup016_leaf10 : FlatLead.scan pivotAgreementCheck 16160 80 = true := by
  decide +kernel

private theorem agreementGroup016_leaf11 : FlatLead.scan pivotAgreementCheck 16240 80 = true := by
  decide +kernel

theorem agreementGroup016 : FlatLead.scan pivotAgreementCheck 15360 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15360) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15360) (left := 80) (right := 160)
    agreementGroup016_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15440) (left := 80) (right := 80)
    agreementGroup016_leaf01 agreementGroup016_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15600) (left := 80) (right := 160)
    agreementGroup016_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15680) (left := 80) (right := 80)
    agreementGroup016_leaf04 agreementGroup016_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15840) (left := 80) (right := 160)
    agreementGroup016_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15920) (left := 80) (right := 80)
    agreementGroup016_leaf07 agreementGroup016_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 16080) (left := 80) (right := 160)
    agreementGroup016_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 16160) (left := 80) (right := 80)
    agreementGroup016_leaf10 agreementGroup016_leaf11))))

end Elkies28.FinalProof
