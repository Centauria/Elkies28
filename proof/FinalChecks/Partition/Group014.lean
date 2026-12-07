import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup014_leaf00 : FlatLead.scan partitionIndexCheck 13440 80 = true := by
  decide +kernel

private theorem partitionGroup014_leaf01 : FlatLead.scan partitionIndexCheck 13520 80 = true := by
  decide +kernel

private theorem partitionGroup014_leaf02 : FlatLead.scan partitionIndexCheck 13600 80 = true := by
  decide +kernel

private theorem partitionGroup014_leaf03 : FlatLead.scan partitionIndexCheck 13680 80 = true := by
  decide +kernel

private theorem partitionGroup014_leaf04 : FlatLead.scan partitionIndexCheck 13760 80 = true := by
  decide +kernel

private theorem partitionGroup014_leaf05 : FlatLead.scan partitionIndexCheck 13840 80 = true := by
  decide +kernel

private theorem partitionGroup014_leaf06 : FlatLead.scan partitionIndexCheck 13920 80 = true := by
  decide +kernel

private theorem partitionGroup014_leaf07 : FlatLead.scan partitionIndexCheck 14000 80 = true := by
  decide +kernel

private theorem partitionGroup014_leaf08 : FlatLead.scan partitionIndexCheck 14080 80 = true := by
  decide +kernel

private theorem partitionGroup014_leaf09 : FlatLead.scan partitionIndexCheck 14160 80 = true := by
  decide +kernel

private theorem partitionGroup014_leaf10 : FlatLead.scan partitionIndexCheck 14240 80 = true := by
  decide +kernel

private theorem partitionGroup014_leaf11 : FlatLead.scan partitionIndexCheck 14320 80 = true := by
  decide +kernel

theorem partitionGroup014 : FlatLead.scan partitionIndexCheck 13440 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 13440) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 13440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 13440) (left := 80) (right := 160)
    partitionGroup014_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 13520) (left := 80) (right := 80)
    partitionGroup014_leaf01 partitionGroup014_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 13680) (left := 80) (right := 160)
    partitionGroup014_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 13760) (left := 80) (right := 80)
    partitionGroup014_leaf04 partitionGroup014_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 13920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 13920) (left := 80) (right := 160)
    partitionGroup014_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 14000) (left := 80) (right := 80)
    partitionGroup014_leaf07 partitionGroup014_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 14160) (left := 80) (right := 160)
    partitionGroup014_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 14240) (left := 80) (right := 80)
    partitionGroup014_leaf10 partitionGroup014_leaf11))))

end Elkies28.FinalProof
