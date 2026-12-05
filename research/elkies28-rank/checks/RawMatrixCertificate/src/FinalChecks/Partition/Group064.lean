import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup064_leaf00 : FlatLead.scan partitionIndexCheck 61440 80 = true := by
  decide +kernel

private theorem partitionGroup064_leaf01 : FlatLead.scan partitionIndexCheck 61520 80 = true := by
  decide +kernel

private theorem partitionGroup064_leaf02 : FlatLead.scan partitionIndexCheck 61600 80 = true := by
  decide +kernel

private theorem partitionGroup064_leaf03 : FlatLead.scan partitionIndexCheck 61680 80 = true := by
  decide +kernel

private theorem partitionGroup064_leaf04 : FlatLead.scan partitionIndexCheck 61760 80 = true := by
  decide +kernel

private theorem partitionGroup064_leaf05 : FlatLead.scan partitionIndexCheck 61840 80 = true := by
  decide +kernel

private theorem partitionGroup064_leaf06 : FlatLead.scan partitionIndexCheck 61920 80 = true := by
  decide +kernel

private theorem partitionGroup064_leaf07 : FlatLead.scan partitionIndexCheck 62000 80 = true := by
  decide +kernel

private theorem partitionGroup064_leaf08 : FlatLead.scan partitionIndexCheck 62080 80 = true := by
  decide +kernel

private theorem partitionGroup064_leaf09 : FlatLead.scan partitionIndexCheck 62160 80 = true := by
  decide +kernel

private theorem partitionGroup064_leaf10 : FlatLead.scan partitionIndexCheck 62240 80 = true := by
  decide +kernel

private theorem partitionGroup064_leaf11 : FlatLead.scan partitionIndexCheck 62320 80 = true := by
  decide +kernel

theorem partitionGroup064 : FlatLead.scan partitionIndexCheck 61440 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 61440) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 61440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 61440) (left := 80) (right := 160)
    partitionGroup064_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 61520) (left := 80) (right := 80)
    partitionGroup064_leaf01 partitionGroup064_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 61680) (left := 80) (right := 160)
    partitionGroup064_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 61760) (left := 80) (right := 80)
    partitionGroup064_leaf04 partitionGroup064_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 61920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 61920) (left := 80) (right := 160)
    partitionGroup064_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 62000) (left := 80) (right := 80)
    partitionGroup064_leaf07 partitionGroup064_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 62160) (left := 80) (right := 160)
    partitionGroup064_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 62240) (left := 80) (right := 80)
    partitionGroup064_leaf10 partitionGroup064_leaf11))))

end Elkies28.FinalProof
