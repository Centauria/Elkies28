import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup020_leaf00 : FlatLead.scan pivotAgreementCheck 19200 80 = true := by
  decide +kernel

private theorem agreementGroup020_leaf01 : FlatLead.scan pivotAgreementCheck 19280 80 = true := by
  decide +kernel

private theorem agreementGroup020_leaf02 : FlatLead.scan pivotAgreementCheck 19360 80 = true := by
  decide +kernel

private theorem agreementGroup020_leaf03 : FlatLead.scan pivotAgreementCheck 19440 80 = true := by
  decide +kernel

private theorem agreementGroup020_leaf04 : FlatLead.scan pivotAgreementCheck 19520 80 = true := by
  decide +kernel

private theorem agreementGroup020_leaf05 : FlatLead.scan pivotAgreementCheck 19600 80 = true := by
  decide +kernel

private theorem agreementGroup020_leaf06 : FlatLead.scan pivotAgreementCheck 19680 80 = true := by
  decide +kernel

private theorem agreementGroup020_leaf07 : FlatLead.scan pivotAgreementCheck 19760 80 = true := by
  decide +kernel

private theorem agreementGroup020_leaf08 : FlatLead.scan pivotAgreementCheck 19840 80 = true := by
  decide +kernel

private theorem agreementGroup020_leaf09 : FlatLead.scan pivotAgreementCheck 19920 80 = true := by
  decide +kernel

private theorem agreementGroup020_leaf10 : FlatLead.scan pivotAgreementCheck 20000 80 = true := by
  decide +kernel

private theorem agreementGroup020_leaf11 : FlatLead.scan pivotAgreementCheck 20080 80 = true := by
  decide +kernel

theorem agreementGroup020 : FlatLead.scan pivotAgreementCheck 19200 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 19200) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 19200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 19200) (left := 80) (right := 160)
    agreementGroup020_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 19280) (left := 80) (right := 80)
    agreementGroup020_leaf01 agreementGroup020_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 19440) (left := 80) (right := 160)
    agreementGroup020_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 19520) (left := 80) (right := 80)
    agreementGroup020_leaf04 agreementGroup020_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 19680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 19680) (left := 80) (right := 160)
    agreementGroup020_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 19760) (left := 80) (right := 80)
    agreementGroup020_leaf07 agreementGroup020_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 19920) (left := 80) (right := 160)
    agreementGroup020_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20000) (left := 80) (right := 80)
    agreementGroup020_leaf10 agreementGroup020_leaf11))))

end Elkies28.FinalProof
