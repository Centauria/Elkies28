import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup064_leaf00 : FlatLead.scan pivotCheck 61440 80 = true := by
  decide +kernel

private theorem pivotGroup064_leaf01 : FlatLead.scan pivotCheck 61520 80 = true := by
  decide +kernel

private theorem pivotGroup064_leaf02 : FlatLead.scan pivotCheck 61600 80 = true := by
  decide +kernel

private theorem pivotGroup064_leaf03 : FlatLead.scan pivotCheck 61680 80 = true := by
  decide +kernel

private theorem pivotGroup064_leaf04 : FlatLead.scan pivotCheck 61760 80 = true := by
  decide +kernel

private theorem pivotGroup064_leaf05 : FlatLead.scan pivotCheck 61840 80 = true := by
  decide +kernel

private theorem pivotGroup064_leaf06 : FlatLead.scan pivotCheck 61920 80 = true := by
  decide +kernel

private theorem pivotGroup064_leaf07 : FlatLead.scan pivotCheck 62000 80 = true := by
  decide +kernel

private theorem pivotGroup064_leaf08 : FlatLead.scan pivotCheck 62080 80 = true := by
  decide +kernel

private theorem pivotGroup064_leaf09 : FlatLead.scan pivotCheck 62160 80 = true := by
  decide +kernel

private theorem pivotGroup064_leaf10 : FlatLead.scan pivotCheck 62240 80 = true := by
  decide +kernel

private theorem pivotGroup064_leaf11 : FlatLead.scan pivotCheck 62320 80 = true := by
  decide +kernel

theorem pivotGroup064 : FlatLead.scan pivotCheck 61440 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 61440) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 61440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 61440) (left := 80) (right := 160)
    pivotGroup064_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 61520) (left := 80) (right := 80)
    pivotGroup064_leaf01 pivotGroup064_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 61680) (left := 80) (right := 160)
    pivotGroup064_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 61760) (left := 80) (right := 80)
    pivotGroup064_leaf04 pivotGroup064_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 61920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 61920) (left := 80) (right := 160)
    pivotGroup064_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 62000) (left := 80) (right := 80)
    pivotGroup064_leaf07 pivotGroup064_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 62160) (left := 80) (right := 160)
    pivotGroup064_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 62240) (left := 80) (right := 80)
    pivotGroup064_leaf10 pivotGroup064_leaf11))))

end Elkies28.FinalProof
