import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup071_leaf00 : FlatLead.scan pivotAgreementCheck 68160 80 = true := by
  decide +kernel

private theorem agreementGroup071_leaf01 : FlatLead.scan pivotAgreementCheck 68240 80 = true := by
  decide +kernel

private theorem agreementGroup071_leaf02 : FlatLead.scan pivotAgreementCheck 68320 80 = true := by
  decide +kernel

private theorem agreementGroup071_leaf03 : FlatLead.scan pivotAgreementCheck 68400 80 = true := by
  decide +kernel

private theorem agreementGroup071_leaf04 : FlatLead.scan pivotAgreementCheck 68480 80 = true := by
  decide +kernel

private theorem agreementGroup071_leaf05 : FlatLead.scan pivotAgreementCheck 68560 80 = true := by
  decide +kernel

private theorem agreementGroup071_leaf06 : FlatLead.scan pivotAgreementCheck 68640 80 = true := by
  decide +kernel

private theorem agreementGroup071_leaf07 : FlatLead.scan pivotAgreementCheck 68720 80 = true := by
  decide +kernel

private theorem agreementGroup071_leaf08 : FlatLead.scan pivotAgreementCheck 68800 80 = true := by
  decide +kernel

private theorem agreementGroup071_leaf09 : FlatLead.scan pivotAgreementCheck 68880 80 = true := by
  decide +kernel

private theorem agreementGroup071_leaf10 : FlatLead.scan pivotAgreementCheck 68960 80 = true := by
  decide +kernel

private theorem agreementGroup071_leaf11 : FlatLead.scan pivotAgreementCheck 69040 80 = true := by
  decide +kernel

theorem agreementGroup071 : FlatLead.scan pivotAgreementCheck 68160 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68160) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68160) (left := 80) (right := 160)
    agreementGroup071_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68240) (left := 80) (right := 80)
    agreementGroup071_leaf01 agreementGroup071_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68400) (left := 80) (right := 160)
    agreementGroup071_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68480) (left := 80) (right := 80)
    agreementGroup071_leaf04 agreementGroup071_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68640) (left := 80) (right := 160)
    agreementGroup071_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68720) (left := 80) (right := 80)
    agreementGroup071_leaf07 agreementGroup071_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68880) (left := 80) (right := 160)
    agreementGroup071_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68960) (left := 80) (right := 80)
    agreementGroup071_leaf10 agreementGroup071_leaf11))))

end Elkies28.FinalProof
