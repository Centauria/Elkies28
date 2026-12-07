import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup039_leaf00 : FlatLead.scan pivotCheck 37440 80 = true := by
  decide +kernel

private theorem pivotGroup039_leaf01 : FlatLead.scan pivotCheck 37520 80 = true := by
  decide +kernel

private theorem pivotGroup039_leaf02 : FlatLead.scan pivotCheck 37600 80 = true := by
  decide +kernel

private theorem pivotGroup039_leaf03 : FlatLead.scan pivotCheck 37680 80 = true := by
  decide +kernel

private theorem pivotGroup039_leaf04 : FlatLead.scan pivotCheck 37760 80 = true := by
  decide +kernel

private theorem pivotGroup039_leaf05 : FlatLead.scan pivotCheck 37840 80 = true := by
  decide +kernel

private theorem pivotGroup039_leaf06 : FlatLead.scan pivotCheck 37920 80 = true := by
  decide +kernel

private theorem pivotGroup039_leaf07 : FlatLead.scan pivotCheck 38000 80 = true := by
  decide +kernel

private theorem pivotGroup039_leaf08 : FlatLead.scan pivotCheck 38080 80 = true := by
  decide +kernel

private theorem pivotGroup039_leaf09 : FlatLead.scan pivotCheck 38160 80 = true := by
  decide +kernel

private theorem pivotGroup039_leaf10 : FlatLead.scan pivotCheck 38240 80 = true := by
  decide +kernel

private theorem pivotGroup039_leaf11 : FlatLead.scan pivotCheck 38320 80 = true := by
  decide +kernel

theorem pivotGroup039 : FlatLead.scan pivotCheck 37440 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 37440) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 37440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 37440) (left := 80) (right := 160)
    pivotGroup039_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 37520) (left := 80) (right := 80)
    pivotGroup039_leaf01 pivotGroup039_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 37680) (left := 80) (right := 160)
    pivotGroup039_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 37760) (left := 80) (right := 80)
    pivotGroup039_leaf04 pivotGroup039_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 37920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 37920) (left := 80) (right := 160)
    pivotGroup039_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 38000) (left := 80) (right := 80)
    pivotGroup039_leaf07 pivotGroup039_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 38160) (left := 80) (right := 160)
    pivotGroup039_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 38240) (left := 80) (right := 80)
    pivotGroup039_leaf10 pivotGroup039_leaf11))))

end Elkies28.FinalProof
