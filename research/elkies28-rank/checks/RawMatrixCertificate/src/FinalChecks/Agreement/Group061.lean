import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup061_leaf00 : FlatLead.scan pivotAgreementCheck 58560 80 = true := by
  decide +kernel

private theorem agreementGroup061_leaf01 : FlatLead.scan pivotAgreementCheck 58640 80 = true := by
  decide +kernel

private theorem agreementGroup061_leaf02 : FlatLead.scan pivotAgreementCheck 58720 80 = true := by
  decide +kernel

private theorem agreementGroup061_leaf03 : FlatLead.scan pivotAgreementCheck 58800 80 = true := by
  decide +kernel

private theorem agreementGroup061_leaf04 : FlatLead.scan pivotAgreementCheck 58880 80 = true := by
  decide +kernel

private theorem agreementGroup061_leaf05 : FlatLead.scan pivotAgreementCheck 58960 80 = true := by
  decide +kernel

private theorem agreementGroup061_leaf06 : FlatLead.scan pivotAgreementCheck 59040 80 = true := by
  decide +kernel

private theorem agreementGroup061_leaf07 : FlatLead.scan pivotAgreementCheck 59120 80 = true := by
  decide +kernel

private theorem agreementGroup061_leaf08 : FlatLead.scan pivotAgreementCheck 59200 80 = true := by
  decide +kernel

private theorem agreementGroup061_leaf09 : FlatLead.scan pivotAgreementCheck 59280 80 = true := by
  decide +kernel

private theorem agreementGroup061_leaf10 : FlatLead.scan pivotAgreementCheck 59360 80 = true := by
  decide +kernel

private theorem agreementGroup061_leaf11 : FlatLead.scan pivotAgreementCheck 59440 80 = true := by
  decide +kernel

theorem agreementGroup061 : FlatLead.scan pivotAgreementCheck 58560 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 58560) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 58560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 58560) (left := 80) (right := 160)
    agreementGroup061_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 58640) (left := 80) (right := 80)
    agreementGroup061_leaf01 agreementGroup061_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 58800) (left := 80) (right := 160)
    agreementGroup061_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 58880) (left := 80) (right := 80)
    agreementGroup061_leaf04 agreementGroup061_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59040) (left := 80) (right := 160)
    agreementGroup061_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59120) (left := 80) (right := 80)
    agreementGroup061_leaf07 agreementGroup061_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59280) (left := 80) (right := 160)
    agreementGroup061_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59360) (left := 80) (right := 80)
    agreementGroup061_leaf10 agreementGroup061_leaf11))))

end Elkies28.FinalProof
