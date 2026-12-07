import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup054_leaf00 : FlatLead.scan pivotAgreementCheck 51840 80 = true := by
  decide +kernel

private theorem agreementGroup054_leaf01 : FlatLead.scan pivotAgreementCheck 51920 80 = true := by
  decide +kernel

private theorem agreementGroup054_leaf02 : FlatLead.scan pivotAgreementCheck 52000 80 = true := by
  decide +kernel

private theorem agreementGroup054_leaf03 : FlatLead.scan pivotAgreementCheck 52080 80 = true := by
  decide +kernel

private theorem agreementGroup054_leaf04 : FlatLead.scan pivotAgreementCheck 52160 80 = true := by
  decide +kernel

private theorem agreementGroup054_leaf05 : FlatLead.scan pivotAgreementCheck 52240 80 = true := by
  decide +kernel

private theorem agreementGroup054_leaf06 : FlatLead.scan pivotAgreementCheck 52320 80 = true := by
  decide +kernel

private theorem agreementGroup054_leaf07 : FlatLead.scan pivotAgreementCheck 52400 80 = true := by
  decide +kernel

private theorem agreementGroup054_leaf08 : FlatLead.scan pivotAgreementCheck 52480 80 = true := by
  decide +kernel

private theorem agreementGroup054_leaf09 : FlatLead.scan pivotAgreementCheck 52560 80 = true := by
  decide +kernel

private theorem agreementGroup054_leaf10 : FlatLead.scan pivotAgreementCheck 52640 80 = true := by
  decide +kernel

private theorem agreementGroup054_leaf11 : FlatLead.scan pivotAgreementCheck 52720 80 = true := by
  decide +kernel

theorem agreementGroup054 : FlatLead.scan pivotAgreementCheck 51840 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51840) (left := 80) (right := 160)
    agreementGroup054_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51920) (left := 80) (right := 80)
    agreementGroup054_leaf01 agreementGroup054_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 52080) (left := 80) (right := 160)
    agreementGroup054_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 52160) (left := 80) (right := 80)
    agreementGroup054_leaf04 agreementGroup054_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 52320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 52320) (left := 80) (right := 160)
    agreementGroup054_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 52400) (left := 80) (right := 80)
    agreementGroup054_leaf07 agreementGroup054_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 52560) (left := 80) (right := 160)
    agreementGroup054_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 52640) (left := 80) (right := 80)
    agreementGroup054_leaf10 agreementGroup054_leaf11))))

end Elkies28.FinalProof
