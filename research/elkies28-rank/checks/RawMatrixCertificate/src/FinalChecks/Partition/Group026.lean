import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup026_leaf00 : FlatLead.scan partitionIndexCheck 24960 80 = true := by
  decide +kernel

private theorem partitionGroup026_leaf01 : FlatLead.scan partitionIndexCheck 25040 80 = true := by
  decide +kernel

private theorem partitionGroup026_leaf02 : FlatLead.scan partitionIndexCheck 25120 80 = true := by
  decide +kernel

private theorem partitionGroup026_leaf03 : FlatLead.scan partitionIndexCheck 25200 80 = true := by
  decide +kernel

private theorem partitionGroup026_leaf04 : FlatLead.scan partitionIndexCheck 25280 80 = true := by
  decide +kernel

private theorem partitionGroup026_leaf05 : FlatLead.scan partitionIndexCheck 25360 80 = true := by
  decide +kernel

private theorem partitionGroup026_leaf06 : FlatLead.scan partitionIndexCheck 25440 80 = true := by
  decide +kernel

private theorem partitionGroup026_leaf07 : FlatLead.scan partitionIndexCheck 25520 80 = true := by
  decide +kernel

private theorem partitionGroup026_leaf08 : FlatLead.scan partitionIndexCheck 25600 80 = true := by
  decide +kernel

private theorem partitionGroup026_leaf09 : FlatLead.scan partitionIndexCheck 25680 80 = true := by
  decide +kernel

private theorem partitionGroup026_leaf10 : FlatLead.scan partitionIndexCheck 25760 80 = true := by
  decide +kernel

private theorem partitionGroup026_leaf11 : FlatLead.scan partitionIndexCheck 25840 80 = true := by
  decide +kernel

theorem partitionGroup026 : FlatLead.scan partitionIndexCheck 24960 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 24960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 24960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 24960) (left := 80) (right := 160)
    partitionGroup026_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 25040) (left := 80) (right := 80)
    partitionGroup026_leaf01 partitionGroup026_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 25200) (left := 80) (right := 160)
    partitionGroup026_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 25280) (left := 80) (right := 80)
    partitionGroup026_leaf04 partitionGroup026_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 25440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 25440) (left := 80) (right := 160)
    partitionGroup026_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 25520) (left := 80) (right := 80)
    partitionGroup026_leaf07 partitionGroup026_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 25680) (left := 80) (right := 160)
    partitionGroup026_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 25760) (left := 80) (right := 80)
    partitionGroup026_leaf10 partitionGroup026_leaf11))))

end Elkies28.FinalProof
