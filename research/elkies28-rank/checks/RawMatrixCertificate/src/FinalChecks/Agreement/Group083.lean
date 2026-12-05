import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup083_leaf00 : FlatLead.scan pivotAgreementCheck 79680 80 = true := by
  decide +kernel

private theorem agreementGroup083_leaf01 : FlatLead.scan pivotAgreementCheck 79760 80 = true := by
  decide +kernel

private theorem agreementGroup083_leaf02 : FlatLead.scan pivotAgreementCheck 79840 80 = true := by
  decide +kernel

private theorem agreementGroup083_leaf03 : FlatLead.scan pivotAgreementCheck 79920 80 = true := by
  decide +kernel

private theorem agreementGroup083_leaf04 : FlatLead.scan pivotAgreementCheck 80000 80 = true := by
  decide +kernel

private theorem agreementGroup083_leaf05 : FlatLead.scan pivotAgreementCheck 80080 80 = true := by
  decide +kernel

private theorem agreementGroup083_leaf06 : FlatLead.scan pivotAgreementCheck 80160 80 = true := by
  decide +kernel

private theorem agreementGroup083_leaf07 : FlatLead.scan pivotAgreementCheck 80240 80 = true := by
  decide +kernel

private theorem agreementGroup083_leaf08 : FlatLead.scan pivotAgreementCheck 80320 80 = true := by
  decide +kernel

private theorem agreementGroup083_leaf09 : FlatLead.scan pivotAgreementCheck 80400 80 = true := by
  decide +kernel

private theorem agreementGroup083_leaf10 : FlatLead.scan pivotAgreementCheck 80480 80 = true := by
  decide +kernel

private theorem agreementGroup083_leaf11 : FlatLead.scan pivotAgreementCheck 80560 80 = true := by
  decide +kernel

theorem agreementGroup083 : FlatLead.scan pivotAgreementCheck 79680 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 79680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 79680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 79680) (left := 80) (right := 160)
    agreementGroup083_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 79760) (left := 80) (right := 80)
    agreementGroup083_leaf01 agreementGroup083_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 79920) (left := 80) (right := 160)
    agreementGroup083_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80000) (left := 80) (right := 80)
    agreementGroup083_leaf04 agreementGroup083_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80160) (left := 80) (right := 160)
    agreementGroup083_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80240) (left := 80) (right := 80)
    agreementGroup083_leaf07 agreementGroup083_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80400) (left := 80) (right := 160)
    agreementGroup083_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80480) (left := 80) (right := 80)
    agreementGroup083_leaf10 agreementGroup083_leaf11))))

end Elkies28.FinalProof
