import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup085_leaf00 : FlatLead.scan partitionIndexCheck 81600 80 = true := by
  decide +kernel

private theorem partitionGroup085_leaf01 : FlatLead.scan partitionIndexCheck 81680 80 = true := by
  decide +kernel

private theorem partitionGroup085_leaf02 : FlatLead.scan partitionIndexCheck 81760 80 = true := by
  decide +kernel

private theorem partitionGroup085_leaf03 : FlatLead.scan partitionIndexCheck 81840 80 = true := by
  decide +kernel

private theorem partitionGroup085_leaf04 : FlatLead.scan partitionIndexCheck 81920 80 = true := by
  decide +kernel

private theorem partitionGroup085_leaf05 : FlatLead.scan partitionIndexCheck 82000 80 = true := by
  decide +kernel

private theorem partitionGroup085_leaf06 : FlatLead.scan partitionIndexCheck 82080 80 = true := by
  decide +kernel

private theorem partitionGroup085_leaf07 : FlatLead.scan partitionIndexCheck 82160 80 = true := by
  decide +kernel

private theorem partitionGroup085_leaf08 : FlatLead.scan partitionIndexCheck 82240 80 = true := by
  decide +kernel

private theorem partitionGroup085_leaf09 : FlatLead.scan partitionIndexCheck 82320 80 = true := by
  decide +kernel

private theorem partitionGroup085_leaf10 : FlatLead.scan partitionIndexCheck 82400 80 = true := by
  decide +kernel

private theorem partitionGroup085_leaf11 : FlatLead.scan partitionIndexCheck 82480 80 = true := by
  decide +kernel

theorem partitionGroup085 : FlatLead.scan partitionIndexCheck 81600 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 81600) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 81600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 81600) (left := 80) (right := 160)
    partitionGroup085_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 81680) (left := 80) (right := 80)
    partitionGroup085_leaf01 partitionGroup085_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 81840) (left := 80) (right := 160)
    partitionGroup085_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 81920) (left := 80) (right := 80)
    partitionGroup085_leaf04 partitionGroup085_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 82080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 82080) (left := 80) (right := 160)
    partitionGroup085_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 82160) (left := 80) (right := 80)
    partitionGroup085_leaf07 partitionGroup085_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 82320) (left := 80) (right := 160)
    partitionGroup085_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 82400) (left := 80) (right := 80)
    partitionGroup085_leaf10 partitionGroup085_leaf11))))

end Elkies28.FinalProof
