import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup027_leaf00 : FlatLead.scan pivotCheck 25920 80 = true := by
  decide +kernel

private theorem pivotGroup027_leaf01 : FlatLead.scan pivotCheck 26000 80 = true := by
  decide +kernel

private theorem pivotGroup027_leaf02 : FlatLead.scan pivotCheck 26080 80 = true := by
  decide +kernel

private theorem pivotGroup027_leaf03 : FlatLead.scan pivotCheck 26160 80 = true := by
  decide +kernel

private theorem pivotGroup027_leaf04 : FlatLead.scan pivotCheck 26240 80 = true := by
  decide +kernel

private theorem pivotGroup027_leaf05 : FlatLead.scan pivotCheck 26320 80 = true := by
  decide +kernel

private theorem pivotGroup027_leaf06 : FlatLead.scan pivotCheck 26400 80 = true := by
  decide +kernel

private theorem pivotGroup027_leaf07 : FlatLead.scan pivotCheck 26480 80 = true := by
  decide +kernel

private theorem pivotGroup027_leaf08 : FlatLead.scan pivotCheck 26560 80 = true := by
  decide +kernel

private theorem pivotGroup027_leaf09 : FlatLead.scan pivotCheck 26640 80 = true := by
  decide +kernel

private theorem pivotGroup027_leaf10 : FlatLead.scan pivotCheck 26720 80 = true := by
  decide +kernel

private theorem pivotGroup027_leaf11 : FlatLead.scan pivotCheck 26800 80 = true := by
  decide +kernel

theorem pivotGroup027 : FlatLead.scan pivotCheck 25920 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 25920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 25920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 25920) (left := 80) (right := 160)
    pivotGroup027_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 26000) (left := 80) (right := 80)
    pivotGroup027_leaf01 pivotGroup027_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 26160) (left := 80) (right := 160)
    pivotGroup027_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 26240) (left := 80) (right := 80)
    pivotGroup027_leaf04 pivotGroup027_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 26400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 26400) (left := 80) (right := 160)
    pivotGroup027_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 26480) (left := 80) (right := 80)
    pivotGroup027_leaf07 pivotGroup027_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 26640) (left := 80) (right := 160)
    pivotGroup027_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 26720) (left := 80) (right := 80)
    pivotGroup027_leaf10 pivotGroup027_leaf11))))

end Elkies28.FinalProof
