import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup081_leaf00 : FlatLead.scan partitionIndexCheck 77760 80 = true := by
  decide +kernel

private theorem partitionGroup081_leaf01 : FlatLead.scan partitionIndexCheck 77840 80 = true := by
  decide +kernel

private theorem partitionGroup081_leaf02 : FlatLead.scan partitionIndexCheck 77920 80 = true := by
  decide +kernel

private theorem partitionGroup081_leaf03 : FlatLead.scan partitionIndexCheck 78000 80 = true := by
  decide +kernel

private theorem partitionGroup081_leaf04 : FlatLead.scan partitionIndexCheck 78080 80 = true := by
  decide +kernel

private theorem partitionGroup081_leaf05 : FlatLead.scan partitionIndexCheck 78160 80 = true := by
  decide +kernel

private theorem partitionGroup081_leaf06 : FlatLead.scan partitionIndexCheck 78240 80 = true := by
  decide +kernel

private theorem partitionGroup081_leaf07 : FlatLead.scan partitionIndexCheck 78320 80 = true := by
  decide +kernel

private theorem partitionGroup081_leaf08 : FlatLead.scan partitionIndexCheck 78400 80 = true := by
  decide +kernel

private theorem partitionGroup081_leaf09 : FlatLead.scan partitionIndexCheck 78480 80 = true := by
  decide +kernel

private theorem partitionGroup081_leaf10 : FlatLead.scan partitionIndexCheck 78560 80 = true := by
  decide +kernel

private theorem partitionGroup081_leaf11 : FlatLead.scan partitionIndexCheck 78640 80 = true := by
  decide +kernel

theorem partitionGroup081 : FlatLead.scan partitionIndexCheck 77760 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 77760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 77760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 77760) (left := 80) (right := 160)
    partitionGroup081_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 77840) (left := 80) (right := 80)
    partitionGroup081_leaf01 partitionGroup081_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 78000) (left := 80) (right := 160)
    partitionGroup081_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 78080) (left := 80) (right := 80)
    partitionGroup081_leaf04 partitionGroup081_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 78240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 78240) (left := 80) (right := 160)
    partitionGroup081_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 78320) (left := 80) (right := 80)
    partitionGroup081_leaf07 partitionGroup081_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 78480) (left := 80) (right := 160)
    partitionGroup081_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 78560) (left := 80) (right := 80)
    partitionGroup081_leaf10 partitionGroup081_leaf11))))

end Elkies28.FinalProof
