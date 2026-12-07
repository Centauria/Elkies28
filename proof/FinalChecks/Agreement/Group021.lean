import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem agreementGroup021_leaf00 : FlatLead.scan pivotAgreementCheck 20160 80 = true := by
  decide +kernel

private theorem agreementGroup021_leaf01 : FlatLead.scan pivotAgreementCheck 20240 80 = true := by
  decide +kernel

private theorem agreementGroup021_leaf02 : FlatLead.scan pivotAgreementCheck 20320 80 = true := by
  decide +kernel

private theorem agreementGroup021_leaf03 : FlatLead.scan pivotAgreementCheck 20400 80 = true := by
  decide +kernel

private theorem agreementGroup021_leaf04 : FlatLead.scan pivotAgreementCheck 20480 80 = true := by
  decide +kernel

private theorem agreementGroup021_leaf05 : FlatLead.scan pivotAgreementCheck 20560 80 = true := by
  decide +kernel

private theorem agreementGroup021_leaf06 : FlatLead.scan pivotAgreementCheck 20640 80 = true := by
  decide +kernel

private theorem agreementGroup021_leaf07 : FlatLead.scan pivotAgreementCheck 20720 80 = true := by
  decide +kernel

private theorem agreementGroup021_leaf08 : FlatLead.scan pivotAgreementCheck 20800 80 = true := by
  decide +kernel

private theorem agreementGroup021_leaf09 : FlatLead.scan pivotAgreementCheck 20880 80 = true := by
  decide +kernel

private theorem agreementGroup021_leaf10 : FlatLead.scan pivotAgreementCheck 20960 80 = true := by
  decide +kernel

private theorem agreementGroup021_leaf11 : FlatLead.scan pivotAgreementCheck 21040 80 = true := by
  decide +kernel

theorem agreementGroup021 : FlatLead.scan pivotAgreementCheck 20160 960 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20160) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20160) (left := 80) (right := 160)
    agreementGroup021_leaf00 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20240) (left := 80) (right := 80)
    agreementGroup021_leaf01 agreementGroup021_leaf02)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20400) (left := 80) (right := 160)
    agreementGroup021_leaf03 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20480) (left := 80) (right := 80)
    agreementGroup021_leaf04 agreementGroup021_leaf05))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20640) (left := 80) (right := 160)
    agreementGroup021_leaf06 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20720) (left := 80) (right := 80)
    agreementGroup021_leaf07 agreementGroup021_leaf08)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20880) (left := 80) (right := 160)
    agreementGroup021_leaf09 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20960) (left := 80) (right := 80)
    agreementGroup021_leaf10 agreementGroup021_leaf11))))

end Elkies28.FinalProof
