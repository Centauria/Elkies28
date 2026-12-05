import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup035_leaf00 : FlatLead.scan partitionIndexCheck 33600 80 = true := by
  decide +kernel

private theorem partitionGroup035_leaf01 : FlatLead.scan partitionIndexCheck 33680 80 = true := by
  decide +kernel

private theorem partitionGroup035_leaf02 : FlatLead.scan partitionIndexCheck 33760 80 = true := by
  decide +kernel

private theorem partitionGroup035_leaf03 : FlatLead.scan partitionIndexCheck 33840 80 = true := by
  decide +kernel

private theorem partitionGroup035_leaf04 : FlatLead.scan partitionIndexCheck 33920 80 = true := by
  decide +kernel

private theorem partitionGroup035_leaf05 : FlatLead.scan partitionIndexCheck 34000 80 = true := by
  decide +kernel

private theorem partitionGroup035_leaf06 : FlatLead.scan partitionIndexCheck 34080 80 = true := by
  decide +kernel

private theorem partitionGroup035_leaf07 : FlatLead.scan partitionIndexCheck 34160 80 = true := by
  decide +kernel

private theorem partitionGroup035_leaf08 : FlatLead.scan partitionIndexCheck 34240 80 = true := by
  decide +kernel

private theorem partitionGroup035_leaf09 : FlatLead.scan partitionIndexCheck 34320 80 = true := by
  decide +kernel

private theorem partitionGroup035_leaf10 : FlatLead.scan partitionIndexCheck 34400 80 = true := by
  decide +kernel

private theorem partitionGroup035_leaf11 : FlatLead.scan partitionIndexCheck 34480 80 = true := by
  decide +kernel

theorem partitionGroup035 : FlatLead.scan partitionIndexCheck 33600 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 33600) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 33600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 33600) (left := 80) (right := 160)
    partitionGroup035_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 33680) (left := 80) (right := 80)
    partitionGroup035_leaf01 partitionGroup035_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 33840) (left := 80) (right := 160)
    partitionGroup035_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 33920) (left := 80) (right := 80)
    partitionGroup035_leaf04 partitionGroup035_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 34080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 34080) (left := 80) (right := 160)
    partitionGroup035_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 34160) (left := 80) (right := 80)
    partitionGroup035_leaf07 partitionGroup035_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 34320) (left := 80) (right := 160)
    partitionGroup035_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 34400) (left := 80) (right := 80)
    partitionGroup035_leaf10 partitionGroup035_leaf11))))

end Elkies28.FinalProof
