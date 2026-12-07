import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup080_leaf00 : FlatLead.scan partitionIndexCheck 76800 80 = true := by
  decide +kernel

private theorem partitionGroup080_leaf01 : FlatLead.scan partitionIndexCheck 76880 80 = true := by
  decide +kernel

private theorem partitionGroup080_leaf02 : FlatLead.scan partitionIndexCheck 76960 80 = true := by
  decide +kernel

private theorem partitionGroup080_leaf03 : FlatLead.scan partitionIndexCheck 77040 80 = true := by
  decide +kernel

private theorem partitionGroup080_leaf04 : FlatLead.scan partitionIndexCheck 77120 80 = true := by
  decide +kernel

private theorem partitionGroup080_leaf05 : FlatLead.scan partitionIndexCheck 77200 80 = true := by
  decide +kernel

private theorem partitionGroup080_leaf06 : FlatLead.scan partitionIndexCheck 77280 80 = true := by
  decide +kernel

private theorem partitionGroup080_leaf07 : FlatLead.scan partitionIndexCheck 77360 80 = true := by
  decide +kernel

private theorem partitionGroup080_leaf08 : FlatLead.scan partitionIndexCheck 77440 80 = true := by
  decide +kernel

private theorem partitionGroup080_leaf09 : FlatLead.scan partitionIndexCheck 77520 80 = true := by
  decide +kernel

private theorem partitionGroup080_leaf10 : FlatLead.scan partitionIndexCheck 77600 80 = true := by
  decide +kernel

private theorem partitionGroup080_leaf11 : FlatLead.scan partitionIndexCheck 77680 80 = true := by
  decide +kernel

theorem partitionGroup080 : FlatLead.scan partitionIndexCheck 76800 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 76800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 76800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 76800) (left := 80) (right := 160)
    partitionGroup080_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 76880) (left := 80) (right := 80)
    partitionGroup080_leaf01 partitionGroup080_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 77040) (left := 80) (right := 160)
    partitionGroup080_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 77120) (left := 80) (right := 80)
    partitionGroup080_leaf04 partitionGroup080_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 77280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 77280) (left := 80) (right := 160)
    partitionGroup080_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 77360) (left := 80) (right := 80)
    partitionGroup080_leaf07 partitionGroup080_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 77520) (left := 80) (right := 160)
    partitionGroup080_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 77600) (left := 80) (right := 80)
    partitionGroup080_leaf10 partitionGroup080_leaf11))))

end Elkies28.FinalProof
