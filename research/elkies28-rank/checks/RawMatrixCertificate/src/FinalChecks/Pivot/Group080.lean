import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup080_leaf00 : FlatLead.scan pivotCheck 76800 80 = true := by
  decide +kernel

private theorem pivotGroup080_leaf01 : FlatLead.scan pivotCheck 76880 80 = true := by
  decide +kernel

private theorem pivotGroup080_leaf02 : FlatLead.scan pivotCheck 76960 80 = true := by
  decide +kernel

private theorem pivotGroup080_leaf03 : FlatLead.scan pivotCheck 77040 80 = true := by
  decide +kernel

private theorem pivotGroup080_leaf04 : FlatLead.scan pivotCheck 77120 80 = true := by
  decide +kernel

private theorem pivotGroup080_leaf05 : FlatLead.scan pivotCheck 77200 80 = true := by
  decide +kernel

private theorem pivotGroup080_leaf06 : FlatLead.scan pivotCheck 77280 80 = true := by
  decide +kernel

private theorem pivotGroup080_leaf07 : FlatLead.scan pivotCheck 77360 80 = true := by
  decide +kernel

private theorem pivotGroup080_leaf08 : FlatLead.scan pivotCheck 77440 80 = true := by
  decide +kernel

private theorem pivotGroup080_leaf09 : FlatLead.scan pivotCheck 77520 80 = true := by
  decide +kernel

private theorem pivotGroup080_leaf10 : FlatLead.scan pivotCheck 77600 80 = true := by
  decide +kernel

private theorem pivotGroup080_leaf11 : FlatLead.scan pivotCheck 77680 80 = true := by
  decide +kernel

theorem pivotGroup080 : FlatLead.scan pivotCheck 76800 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 76800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 76800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 76800) (left := 80) (right := 160)
    pivotGroup080_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 76880) (left := 80) (right := 80)
    pivotGroup080_leaf01 pivotGroup080_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 77040) (left := 80) (right := 160)
    pivotGroup080_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 77120) (left := 80) (right := 80)
    pivotGroup080_leaf04 pivotGroup080_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 77280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 77280) (left := 80) (right := 160)
    pivotGroup080_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 77360) (left := 80) (right := 80)
    pivotGroup080_leaf07 pivotGroup080_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 77520) (left := 80) (right := 160)
    pivotGroup080_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 77600) (left := 80) (right := 80)
    pivotGroup080_leaf10 pivotGroup080_leaf11))))

end Elkies28.FinalProof
