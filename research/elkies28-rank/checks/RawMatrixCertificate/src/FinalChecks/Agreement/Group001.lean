import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup001_leaf00 : FlatLead.scan pivotAgreementCheck 960 80 = true := by
  decide +kernel

private theorem agreementGroup001_leaf01 : FlatLead.scan pivotAgreementCheck 1040 80 = true := by
  decide +kernel

private theorem agreementGroup001_leaf02 : FlatLead.scan pivotAgreementCheck 1120 80 = true := by
  decide +kernel

private theorem agreementGroup001_leaf03 : FlatLead.scan pivotAgreementCheck 1200 80 = true := by
  decide +kernel

private theorem agreementGroup001_leaf04 : FlatLead.scan pivotAgreementCheck 1280 80 = true := by
  decide +kernel

private theorem agreementGroup001_leaf05 : FlatLead.scan pivotAgreementCheck 1360 80 = true := by
  decide +kernel

private theorem agreementGroup001_leaf06 : FlatLead.scan pivotAgreementCheck 1440 80 = true := by
  decide +kernel

private theorem agreementGroup001_leaf07 : FlatLead.scan pivotAgreementCheck 1520 80 = true := by
  decide +kernel

private theorem agreementGroup001_leaf08 : FlatLead.scan pivotAgreementCheck 1600 80 = true := by
  decide +kernel

private theorem agreementGroup001_leaf09 : FlatLead.scan pivotAgreementCheck 1680 80 = true := by
  decide +kernel

private theorem agreementGroup001_leaf10 : FlatLead.scan pivotAgreementCheck 1760 80 = true := by
  decide +kernel

private theorem agreementGroup001_leaf11 : FlatLead.scan pivotAgreementCheck 1840 80 = true := by
  decide +kernel

theorem agreementGroup001 : FlatLead.scan pivotAgreementCheck 960 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 960) (left := 80) (right := 160)
    agreementGroup001_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1040) (left := 80) (right := 80)
    agreementGroup001_leaf01 agreementGroup001_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1200) (left := 80) (right := 160)
    agreementGroup001_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1280) (left := 80) (right := 80)
    agreementGroup001_leaf04 agreementGroup001_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1440) (left := 80) (right := 160)
    agreementGroup001_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1520) (left := 80) (right := 80)
    agreementGroup001_leaf07 agreementGroup001_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1680) (left := 80) (right := 160)
    agreementGroup001_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1760) (left := 80) (right := 80)
    agreementGroup001_leaf10 agreementGroup001_leaf11))))

end Elkies28.FinalProof
