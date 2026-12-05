import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup021_leaf00 : FlatLead.scan pivotCheck 20160 80 = true := by
  decide +kernel

private theorem pivotGroup021_leaf01 : FlatLead.scan pivotCheck 20240 80 = true := by
  decide +kernel

private theorem pivotGroup021_leaf02 : FlatLead.scan pivotCheck 20320 80 = true := by
  decide +kernel

private theorem pivotGroup021_leaf03 : FlatLead.scan pivotCheck 20400 80 = true := by
  decide +kernel

private theorem pivotGroup021_leaf04 : FlatLead.scan pivotCheck 20480 80 = true := by
  decide +kernel

private theorem pivotGroup021_leaf05 : FlatLead.scan pivotCheck 20560 80 = true := by
  decide +kernel

private theorem pivotGroup021_leaf06 : FlatLead.scan pivotCheck 20640 80 = true := by
  decide +kernel

private theorem pivotGroup021_leaf07 : FlatLead.scan pivotCheck 20720 80 = true := by
  decide +kernel

private theorem pivotGroup021_leaf08 : FlatLead.scan pivotCheck 20800 80 = true := by
  decide +kernel

private theorem pivotGroup021_leaf09 : FlatLead.scan pivotCheck 20880 80 = true := by
  decide +kernel

private theorem pivotGroup021_leaf10 : FlatLead.scan pivotCheck 20960 80 = true := by
  decide +kernel

private theorem pivotGroup021_leaf11 : FlatLead.scan pivotCheck 21040 80 = true := by
  decide +kernel

theorem pivotGroup021 : FlatLead.scan pivotCheck 20160 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 20160) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 20160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 20160) (left := 80) (right := 160)
    pivotGroup021_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 20240) (left := 80) (right := 80)
    pivotGroup021_leaf01 pivotGroup021_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 20400) (left := 80) (right := 160)
    pivotGroup021_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 20480) (left := 80) (right := 80)
    pivotGroup021_leaf04 pivotGroup021_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 20640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 20640) (left := 80) (right := 160)
    pivotGroup021_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 20720) (left := 80) (right := 80)
    pivotGroup021_leaf07 pivotGroup021_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 20880) (left := 80) (right := 160)
    pivotGroup021_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 20960) (left := 80) (right := 80)
    pivotGroup021_leaf10 pivotGroup021_leaf11))))

end Elkies28.FinalProof
