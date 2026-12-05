import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup079_leaf00 : FlatLead.scan pivotCheck 75840 80 = true := by
  decide +kernel

private theorem pivotGroup079_leaf01 : FlatLead.scan pivotCheck 75920 80 = true := by
  decide +kernel

private theorem pivotGroup079_leaf02 : FlatLead.scan pivotCheck 76000 80 = true := by
  decide +kernel

private theorem pivotGroup079_leaf03 : FlatLead.scan pivotCheck 76080 80 = true := by
  decide +kernel

private theorem pivotGroup079_leaf04 : FlatLead.scan pivotCheck 76160 80 = true := by
  decide +kernel

private theorem pivotGroup079_leaf05 : FlatLead.scan pivotCheck 76240 80 = true := by
  decide +kernel

private theorem pivotGroup079_leaf06 : FlatLead.scan pivotCheck 76320 80 = true := by
  decide +kernel

private theorem pivotGroup079_leaf07 : FlatLead.scan pivotCheck 76400 80 = true := by
  decide +kernel

private theorem pivotGroup079_leaf08 : FlatLead.scan pivotCheck 76480 80 = true := by
  decide +kernel

private theorem pivotGroup079_leaf09 : FlatLead.scan pivotCheck 76560 80 = true := by
  decide +kernel

private theorem pivotGroup079_leaf10 : FlatLead.scan pivotCheck 76640 80 = true := by
  decide +kernel

private theorem pivotGroup079_leaf11 : FlatLead.scan pivotCheck 76720 80 = true := by
  decide +kernel

theorem pivotGroup079 : FlatLead.scan pivotCheck 75840 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 75840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 75840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 75840) (left := 80) (right := 160)
    pivotGroup079_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 75920) (left := 80) (right := 80)
    pivotGroup079_leaf01 pivotGroup079_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 76080) (left := 80) (right := 160)
    pivotGroup079_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 76160) (left := 80) (right := 80)
    pivotGroup079_leaf04 pivotGroup079_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 76320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 76320) (left := 80) (right := 160)
    pivotGroup079_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 76400) (left := 80) (right := 80)
    pivotGroup079_leaf07 pivotGroup079_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 76560) (left := 80) (right := 160)
    pivotGroup079_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 76640) (left := 80) (right := 80)
    pivotGroup079_leaf10 pivotGroup079_leaf11))))

end Elkies28.FinalProof
