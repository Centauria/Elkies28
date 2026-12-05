import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup043_leaf00 : FlatLead.scan partitionIndexCheck 41280 80 = true := by
  decide +kernel

private theorem partitionGroup043_leaf01 : FlatLead.scan partitionIndexCheck 41360 80 = true := by
  decide +kernel

private theorem partitionGroup043_leaf02 : FlatLead.scan partitionIndexCheck 41440 80 = true := by
  decide +kernel

private theorem partitionGroup043_leaf03 : FlatLead.scan partitionIndexCheck 41520 80 = true := by
  decide +kernel

private theorem partitionGroup043_leaf04 : FlatLead.scan partitionIndexCheck 41600 80 = true := by
  decide +kernel

private theorem partitionGroup043_leaf05 : FlatLead.scan partitionIndexCheck 41680 80 = true := by
  decide +kernel

private theorem partitionGroup043_leaf06 : FlatLead.scan partitionIndexCheck 41760 80 = true := by
  decide +kernel

private theorem partitionGroup043_leaf07 : FlatLead.scan partitionIndexCheck 41840 80 = true := by
  decide +kernel

private theorem partitionGroup043_leaf08 : FlatLead.scan partitionIndexCheck 41920 80 = true := by
  decide +kernel

private theorem partitionGroup043_leaf09 : FlatLead.scan partitionIndexCheck 42000 80 = true := by
  decide +kernel

private theorem partitionGroup043_leaf10 : FlatLead.scan partitionIndexCheck 42080 80 = true := by
  decide +kernel

private theorem partitionGroup043_leaf11 : FlatLead.scan partitionIndexCheck 42160 80 = true := by
  decide +kernel

theorem partitionGroup043 : FlatLead.scan partitionIndexCheck 41280 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 41280) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 41280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 41280) (left := 80) (right := 160)
    partitionGroup043_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 41360) (left := 80) (right := 80)
    partitionGroup043_leaf01 partitionGroup043_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 41520) (left := 80) (right := 160)
    partitionGroup043_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 41600) (left := 80) (right := 80)
    partitionGroup043_leaf04 partitionGroup043_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 41760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 41760) (left := 80) (right := 160)
    partitionGroup043_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 41840) (left := 80) (right := 80)
    partitionGroup043_leaf07 partitionGroup043_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 42000) (left := 80) (right := 160)
    partitionGroup043_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 42080) (left := 80) (right := 80)
    partitionGroup043_leaf10 partitionGroup043_leaf11))))

end Elkies28.FinalProof
