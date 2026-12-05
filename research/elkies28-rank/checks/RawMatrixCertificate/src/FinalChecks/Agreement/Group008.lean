import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup008_leaf00 : FlatLead.scan pivotAgreementCheck 7680 80 = true := by
  decide +kernel

private theorem agreementGroup008_leaf01 : FlatLead.scan pivotAgreementCheck 7760 80 = true := by
  decide +kernel

private theorem agreementGroup008_leaf02 : FlatLead.scan pivotAgreementCheck 7840 80 = true := by
  decide +kernel

private theorem agreementGroup008_leaf03 : FlatLead.scan pivotAgreementCheck 7920 80 = true := by
  decide +kernel

private theorem agreementGroup008_leaf04 : FlatLead.scan pivotAgreementCheck 8000 80 = true := by
  decide +kernel

private theorem agreementGroup008_leaf05 : FlatLead.scan pivotAgreementCheck 8080 80 = true := by
  decide +kernel

private theorem agreementGroup008_leaf06 : FlatLead.scan pivotAgreementCheck 8160 80 = true := by
  decide +kernel

private theorem agreementGroup008_leaf07 : FlatLead.scan pivotAgreementCheck 8240 80 = true := by
  decide +kernel

private theorem agreementGroup008_leaf08 : FlatLead.scan pivotAgreementCheck 8320 80 = true := by
  decide +kernel

private theorem agreementGroup008_leaf09 : FlatLead.scan pivotAgreementCheck 8400 80 = true := by
  decide +kernel

private theorem agreementGroup008_leaf10 : FlatLead.scan pivotAgreementCheck 8480 80 = true := by
  decide +kernel

private theorem agreementGroup008_leaf11 : FlatLead.scan pivotAgreementCheck 8560 80 = true := by
  decide +kernel

theorem agreementGroup008 : FlatLead.scan pivotAgreementCheck 7680 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7680) (left := 80) (right := 160)
    agreementGroup008_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7760) (left := 80) (right := 80)
    agreementGroup008_leaf01 agreementGroup008_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7920) (left := 80) (right := 160)
    agreementGroup008_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8000) (left := 80) (right := 80)
    agreementGroup008_leaf04 agreementGroup008_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8160) (left := 80) (right := 160)
    agreementGroup008_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8240) (left := 80) (right := 80)
    agreementGroup008_leaf07 agreementGroup008_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8400) (left := 80) (right := 160)
    agreementGroup008_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 8480) (left := 80) (right := 80)
    agreementGroup008_leaf10 agreementGroup008_leaf11))))

end Elkies28.FinalProof
