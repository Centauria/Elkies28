import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup079_leaf00 : FlatLead.scan partitionIndexCheck 75840 80 = true := by
  decide +kernel

private theorem partitionGroup079_leaf01 : FlatLead.scan partitionIndexCheck 75920 80 = true := by
  decide +kernel

private theorem partitionGroup079_leaf02 : FlatLead.scan partitionIndexCheck 76000 80 = true := by
  decide +kernel

private theorem partitionGroup079_leaf03 : FlatLead.scan partitionIndexCheck 76080 80 = true := by
  decide +kernel

private theorem partitionGroup079_leaf04 : FlatLead.scan partitionIndexCheck 76160 80 = true := by
  decide +kernel

private theorem partitionGroup079_leaf05 : FlatLead.scan partitionIndexCheck 76240 80 = true := by
  decide +kernel

private theorem partitionGroup079_leaf06 : FlatLead.scan partitionIndexCheck 76320 80 = true := by
  decide +kernel

private theorem partitionGroup079_leaf07 : FlatLead.scan partitionIndexCheck 76400 80 = true := by
  decide +kernel

private theorem partitionGroup079_leaf08 : FlatLead.scan partitionIndexCheck 76480 80 = true := by
  decide +kernel

private theorem partitionGroup079_leaf09 : FlatLead.scan partitionIndexCheck 76560 80 = true := by
  decide +kernel

private theorem partitionGroup079_leaf10 : FlatLead.scan partitionIndexCheck 76640 80 = true := by
  decide +kernel

private theorem partitionGroup079_leaf11 : FlatLead.scan partitionIndexCheck 76720 80 = true := by
  decide +kernel

theorem partitionGroup079 : FlatLead.scan partitionIndexCheck 75840 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 75840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 75840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 75840) (left := 80) (right := 160)
    partitionGroup079_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 75920) (left := 80) (right := 80)
    partitionGroup079_leaf01 partitionGroup079_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 76080) (left := 80) (right := 160)
    partitionGroup079_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 76160) (left := 80) (right := 80)
    partitionGroup079_leaf04 partitionGroup079_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 76320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 76320) (left := 80) (right := 160)
    partitionGroup079_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 76400) (left := 80) (right := 80)
    partitionGroup079_leaf07 partitionGroup079_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 76560) (left := 80) (right := 160)
    partitionGroup079_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 76640) (left := 80) (right := 80)
    partitionGroup079_leaf10 partitionGroup079_leaf11))))

end Elkies28.FinalProof
