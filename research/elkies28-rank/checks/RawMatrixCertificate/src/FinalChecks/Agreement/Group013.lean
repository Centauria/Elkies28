import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup013_leaf00 : FlatLead.scan pivotAgreementCheck 12480 80 = true := by
  decide +kernel

private theorem agreementGroup013_leaf01 : FlatLead.scan pivotAgreementCheck 12560 80 = true := by
  decide +kernel

private theorem agreementGroup013_leaf02 : FlatLead.scan pivotAgreementCheck 12640 80 = true := by
  decide +kernel

private theorem agreementGroup013_leaf03 : FlatLead.scan pivotAgreementCheck 12720 80 = true := by
  decide +kernel

private theorem agreementGroup013_leaf04 : FlatLead.scan pivotAgreementCheck 12800 80 = true := by
  decide +kernel

private theorem agreementGroup013_leaf05 : FlatLead.scan pivotAgreementCheck 12880 80 = true := by
  decide +kernel

private theorem agreementGroup013_leaf06 : FlatLead.scan pivotAgreementCheck 12960 80 = true := by
  decide +kernel

private theorem agreementGroup013_leaf07 : FlatLead.scan pivotAgreementCheck 13040 80 = true := by
  decide +kernel

private theorem agreementGroup013_leaf08 : FlatLead.scan pivotAgreementCheck 13120 80 = true := by
  decide +kernel

private theorem agreementGroup013_leaf09 : FlatLead.scan pivotAgreementCheck 13200 80 = true := by
  decide +kernel

private theorem agreementGroup013_leaf10 : FlatLead.scan pivotAgreementCheck 13280 80 = true := by
  decide +kernel

private theorem agreementGroup013_leaf11 : FlatLead.scan pivotAgreementCheck 13360 80 = true := by
  decide +kernel

theorem agreementGroup013 : FlatLead.scan pivotAgreementCheck 12480 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12480) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12480) (left := 80) (right := 160)
    agreementGroup013_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12560) (left := 80) (right := 80)
    agreementGroup013_leaf01 agreementGroup013_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12720) (left := 80) (right := 160)
    agreementGroup013_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12800) (left := 80) (right := 80)
    agreementGroup013_leaf04 agreementGroup013_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12960) (left := 80) (right := 160)
    agreementGroup013_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 13040) (left := 80) (right := 80)
    agreementGroup013_leaf07 agreementGroup013_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 13200) (left := 80) (right := 160)
    agreementGroup013_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 13280) (left := 80) (right := 80)
    agreementGroup013_leaf10 agreementGroup013_leaf11))))

end Elkies28.FinalProof
