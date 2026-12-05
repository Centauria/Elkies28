import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup081_leaf00 : FlatLead.scan pivotCheck 77760 80 = true := by
  decide +kernel

private theorem pivotGroup081_leaf01 : FlatLead.scan pivotCheck 77840 80 = true := by
  decide +kernel

private theorem pivotGroup081_leaf02 : FlatLead.scan pivotCheck 77920 80 = true := by
  decide +kernel

private theorem pivotGroup081_leaf03 : FlatLead.scan pivotCheck 78000 80 = true := by
  decide +kernel

private theorem pivotGroup081_leaf04 : FlatLead.scan pivotCheck 78080 80 = true := by
  decide +kernel

private theorem pivotGroup081_leaf05 : FlatLead.scan pivotCheck 78160 80 = true := by
  decide +kernel

private theorem pivotGroup081_leaf06 : FlatLead.scan pivotCheck 78240 80 = true := by
  decide +kernel

private theorem pivotGroup081_leaf07 : FlatLead.scan pivotCheck 78320 80 = true := by
  decide +kernel

private theorem pivotGroup081_leaf08 : FlatLead.scan pivotCheck 78400 80 = true := by
  decide +kernel

private theorem pivotGroup081_leaf09 : FlatLead.scan pivotCheck 78480 80 = true := by
  decide +kernel

private theorem pivotGroup081_leaf10 : FlatLead.scan pivotCheck 78560 80 = true := by
  decide +kernel

private theorem pivotGroup081_leaf11 : FlatLead.scan pivotCheck 78640 80 = true := by
  decide +kernel

theorem pivotGroup081 : FlatLead.scan pivotCheck 77760 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 77760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 77760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 77760) (left := 80) (right := 160)
    pivotGroup081_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 77840) (left := 80) (right := 80)
    pivotGroup081_leaf01 pivotGroup081_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 78000) (left := 80) (right := 160)
    pivotGroup081_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 78080) (left := 80) (right := 80)
    pivotGroup081_leaf04 pivotGroup081_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 78240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 78240) (left := 80) (right := 160)
    pivotGroup081_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 78320) (left := 80) (right := 80)
    pivotGroup081_leaf07 pivotGroup081_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 78480) (left := 80) (right := 160)
    pivotGroup081_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 78560) (left := 80) (right := 80)
    pivotGroup081_leaf10 pivotGroup081_leaf11))))

end Elkies28.FinalProof
