import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup082_leaf00 : FlatLead.scan pivotAgreementCheck 78720 80 = true := by
  decide +kernel

private theorem agreementGroup082_leaf01 : FlatLead.scan pivotAgreementCheck 78800 80 = true := by
  decide +kernel

private theorem agreementGroup082_leaf02 : FlatLead.scan pivotAgreementCheck 78880 80 = true := by
  decide +kernel

private theorem agreementGroup082_leaf03 : FlatLead.scan pivotAgreementCheck 78960 80 = true := by
  decide +kernel

private theorem agreementGroup082_leaf04 : FlatLead.scan pivotAgreementCheck 79040 80 = true := by
  decide +kernel

private theorem agreementGroup082_leaf05 : FlatLead.scan pivotAgreementCheck 79120 80 = true := by
  decide +kernel

private theorem agreementGroup082_leaf06 : FlatLead.scan pivotAgreementCheck 79200 80 = true := by
  decide +kernel

private theorem agreementGroup082_leaf07 : FlatLead.scan pivotAgreementCheck 79280 80 = true := by
  decide +kernel

private theorem agreementGroup082_leaf08 : FlatLead.scan pivotAgreementCheck 79360 80 = true := by
  decide +kernel

private theorem agreementGroup082_leaf09 : FlatLead.scan pivotAgreementCheck 79440 80 = true := by
  decide +kernel

private theorem agreementGroup082_leaf10 : FlatLead.scan pivotAgreementCheck 79520 80 = true := by
  decide +kernel

private theorem agreementGroup082_leaf11 : FlatLead.scan pivotAgreementCheck 79600 80 = true := by
  decide +kernel

theorem agreementGroup082 : FlatLead.scan pivotAgreementCheck 78720 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78720) (left := 80) (right := 160)
    agreementGroup082_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78800) (left := 80) (right := 80)
    agreementGroup082_leaf01 agreementGroup082_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78960) (left := 80) (right := 160)
    agreementGroup082_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 79040) (left := 80) (right := 80)
    agreementGroup082_leaf04 agreementGroup082_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 79200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 79200) (left := 80) (right := 160)
    agreementGroup082_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 79280) (left := 80) (right := 80)
    agreementGroup082_leaf07 agreementGroup082_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 79440) (left := 80) (right := 160)
    agreementGroup082_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 79520) (left := 80) (right := 80)
    agreementGroup082_leaf10 agreementGroup082_leaf11))))

end Elkies28.FinalProof
