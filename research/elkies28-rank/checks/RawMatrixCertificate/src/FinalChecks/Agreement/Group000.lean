import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup000_leaf00 : FlatLead.scan pivotAgreementCheck 0 80 = true := by
  decide +kernel

private theorem agreementGroup000_leaf01 : FlatLead.scan pivotAgreementCheck 80 80 = true := by
  decide +kernel

private theorem agreementGroup000_leaf02 : FlatLead.scan pivotAgreementCheck 160 80 = true := by
  decide +kernel

private theorem agreementGroup000_leaf03 : FlatLead.scan pivotAgreementCheck 240 80 = true := by
  decide +kernel

private theorem agreementGroup000_leaf04 : FlatLead.scan pivotAgreementCheck 320 80 = true := by
  decide +kernel

private theorem agreementGroup000_leaf05 : FlatLead.scan pivotAgreementCheck 400 80 = true := by
  decide +kernel

private theorem agreementGroup000_leaf06 : FlatLead.scan pivotAgreementCheck 480 80 = true := by
  decide +kernel

private theorem agreementGroup000_leaf07 : FlatLead.scan pivotAgreementCheck 560 80 = true := by
  decide +kernel

private theorem agreementGroup000_leaf08 : FlatLead.scan pivotAgreementCheck 640 80 = true := by
  decide +kernel

private theorem agreementGroup000_leaf09 : FlatLead.scan pivotAgreementCheck 720 80 = true := by
  decide +kernel

private theorem agreementGroup000_leaf10 : FlatLead.scan pivotAgreementCheck 800 80 = true := by
  decide +kernel

private theorem agreementGroup000_leaf11 : FlatLead.scan pivotAgreementCheck 880 80 = true := by
  decide +kernel

theorem agreementGroup000 : FlatLead.scan pivotAgreementCheck 0 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 0) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 0) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 0) (left := 80) (right := 160)
    agreementGroup000_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80) (left := 80) (right := 80)
    agreementGroup000_leaf01 agreementGroup000_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 240) (left := 80) (right := 160)
    agreementGroup000_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 320) (left := 80) (right := 80)
    agreementGroup000_leaf04 agreementGroup000_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 480) (left := 80) (right := 160)
    agreementGroup000_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 560) (left := 80) (right := 80)
    agreementGroup000_leaf07 agreementGroup000_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 720) (left := 80) (right := 160)
    agreementGroup000_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 800) (left := 80) (right := 80)
    agreementGroup000_leaf10 agreementGroup000_leaf11))))

end Elkies28.FinalProof
