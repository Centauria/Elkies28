import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup026_leaf00 : FlatLead.scan pivotCheck 24960 80 = true := by
  decide +kernel

private theorem pivotGroup026_leaf01 : FlatLead.scan pivotCheck 25040 80 = true := by
  decide +kernel

private theorem pivotGroup026_leaf02 : FlatLead.scan pivotCheck 25120 80 = true := by
  decide +kernel

private theorem pivotGroup026_leaf03 : FlatLead.scan pivotCheck 25200 80 = true := by
  decide +kernel

private theorem pivotGroup026_leaf04 : FlatLead.scan pivotCheck 25280 80 = true := by
  decide +kernel

private theorem pivotGroup026_leaf05 : FlatLead.scan pivotCheck 25360 80 = true := by
  decide +kernel

private theorem pivotGroup026_leaf06 : FlatLead.scan pivotCheck 25440 80 = true := by
  decide +kernel

private theorem pivotGroup026_leaf07 : FlatLead.scan pivotCheck 25520 80 = true := by
  decide +kernel

private theorem pivotGroup026_leaf08 : FlatLead.scan pivotCheck 25600 80 = true := by
  decide +kernel

private theorem pivotGroup026_leaf09 : FlatLead.scan pivotCheck 25680 80 = true := by
  decide +kernel

private theorem pivotGroup026_leaf10 : FlatLead.scan pivotCheck 25760 80 = true := by
  decide +kernel

private theorem pivotGroup026_leaf11 : FlatLead.scan pivotCheck 25840 80 = true := by
  decide +kernel

theorem pivotGroup026 : FlatLead.scan pivotCheck 24960 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 24960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 24960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 24960) (left := 80) (right := 160)
    pivotGroup026_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 25040) (left := 80) (right := 80)
    pivotGroup026_leaf01 pivotGroup026_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 25200) (left := 80) (right := 160)
    pivotGroup026_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 25280) (left := 80) (right := 80)
    pivotGroup026_leaf04 pivotGroup026_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 25440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 25440) (left := 80) (right := 160)
    pivotGroup026_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 25520) (left := 80) (right := 80)
    pivotGroup026_leaf07 pivotGroup026_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 25680) (left := 80) (right := 160)
    pivotGroup026_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 25760) (left := 80) (right := 80)
    pivotGroup026_leaf10 pivotGroup026_leaf11))))

end Elkies28.FinalProof
