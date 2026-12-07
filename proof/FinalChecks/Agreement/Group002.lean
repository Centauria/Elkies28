import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup002_leaf00 : FlatLead.scan pivotAgreementCheck 1920 80 = true := by
  decide +kernel

private theorem agreementGroup002_leaf01 : FlatLead.scan pivotAgreementCheck 2000 80 = true := by
  decide +kernel

private theorem agreementGroup002_leaf02 : FlatLead.scan pivotAgreementCheck 2080 80 = true := by
  decide +kernel

private theorem agreementGroup002_leaf03 : FlatLead.scan pivotAgreementCheck 2160 80 = true := by
  decide +kernel

private theorem agreementGroup002_leaf04 : FlatLead.scan pivotAgreementCheck 2240 80 = true := by
  decide +kernel

private theorem agreementGroup002_leaf05 : FlatLead.scan pivotAgreementCheck 2320 80 = true := by
  decide +kernel

private theorem agreementGroup002_leaf06 : FlatLead.scan pivotAgreementCheck 2400 80 = true := by
  decide +kernel

private theorem agreementGroup002_leaf07 : FlatLead.scan pivotAgreementCheck 2480 80 = true := by
  decide +kernel

private theorem agreementGroup002_leaf08 : FlatLead.scan pivotAgreementCheck 2560 80 = true := by
  decide +kernel

private theorem agreementGroup002_leaf09 : FlatLead.scan pivotAgreementCheck 2640 80 = true := by
  decide +kernel

private theorem agreementGroup002_leaf10 : FlatLead.scan pivotAgreementCheck 2720 80 = true := by
  decide +kernel

private theorem agreementGroup002_leaf11 : FlatLead.scan pivotAgreementCheck 2800 80 = true := by
  decide +kernel

theorem agreementGroup002 : FlatLead.scan pivotAgreementCheck 1920 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1920) (left := 80) (right := 160)
    agreementGroup002_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2000) (left := 80) (right := 80)
    agreementGroup002_leaf01 agreementGroup002_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2160) (left := 80) (right := 160)
    agreementGroup002_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2240) (left := 80) (right := 80)
    agreementGroup002_leaf04 agreementGroup002_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2400) (left := 80) (right := 160)
    agreementGroup002_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2480) (left := 80) (right := 80)
    agreementGroup002_leaf07 agreementGroup002_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2640) (left := 80) (right := 160)
    agreementGroup002_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2720) (left := 80) (right := 80)
    agreementGroup002_leaf10 agreementGroup002_leaf11))))

end Elkies28.FinalProof
