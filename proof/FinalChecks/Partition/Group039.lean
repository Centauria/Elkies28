import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup039_leaf00 : FlatLead.scan partitionIndexCheck 37440 80 = true := by
  decide +kernel

private theorem partitionGroup039_leaf01 : FlatLead.scan partitionIndexCheck 37520 80 = true := by
  decide +kernel

private theorem partitionGroup039_leaf02 : FlatLead.scan partitionIndexCheck 37600 80 = true := by
  decide +kernel

private theorem partitionGroup039_leaf03 : FlatLead.scan partitionIndexCheck 37680 80 = true := by
  decide +kernel

private theorem partitionGroup039_leaf04 : FlatLead.scan partitionIndexCheck 37760 80 = true := by
  decide +kernel

private theorem partitionGroup039_leaf05 : FlatLead.scan partitionIndexCheck 37840 80 = true := by
  decide +kernel

private theorem partitionGroup039_leaf06 : FlatLead.scan partitionIndexCheck 37920 80 = true := by
  decide +kernel

private theorem partitionGroup039_leaf07 : FlatLead.scan partitionIndexCheck 38000 80 = true := by
  decide +kernel

private theorem partitionGroup039_leaf08 : FlatLead.scan partitionIndexCheck 38080 80 = true := by
  decide +kernel

private theorem partitionGroup039_leaf09 : FlatLead.scan partitionIndexCheck 38160 80 = true := by
  decide +kernel

private theorem partitionGroup039_leaf10 : FlatLead.scan partitionIndexCheck 38240 80 = true := by
  decide +kernel

private theorem partitionGroup039_leaf11 : FlatLead.scan partitionIndexCheck 38320 80 = true := by
  decide +kernel

theorem partitionGroup039 : FlatLead.scan partitionIndexCheck 37440 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 37440) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 37440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 37440) (left := 80) (right := 160)
    partitionGroup039_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 37520) (left := 80) (right := 80)
    partitionGroup039_leaf01 partitionGroup039_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 37680) (left := 80) (right := 160)
    partitionGroup039_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 37760) (left := 80) (right := 80)
    partitionGroup039_leaf04 partitionGroup039_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 37920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 37920) (left := 80) (right := 160)
    partitionGroup039_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 38000) (left := 80) (right := 80)
    partitionGroup039_leaf07 partitionGroup039_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 38160) (left := 80) (right := 160)
    partitionGroup039_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 38240) (left := 80) (right := 80)
    partitionGroup039_leaf10 partitionGroup039_leaf11))))

end Elkies28.FinalProof
