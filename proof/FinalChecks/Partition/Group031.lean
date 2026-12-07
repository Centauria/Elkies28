import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup031_leaf00 : FlatLead.scan partitionIndexCheck 29760 80 = true := by
  decide +kernel

private theorem partitionGroup031_leaf01 : FlatLead.scan partitionIndexCheck 29840 80 = true := by
  decide +kernel

private theorem partitionGroup031_leaf02 : FlatLead.scan partitionIndexCheck 29920 80 = true := by
  decide +kernel

private theorem partitionGroup031_leaf03 : FlatLead.scan partitionIndexCheck 30000 80 = true := by
  decide +kernel

private theorem partitionGroup031_leaf04 : FlatLead.scan partitionIndexCheck 30080 80 = true := by
  decide +kernel

private theorem partitionGroup031_leaf05 : FlatLead.scan partitionIndexCheck 30160 80 = true := by
  decide +kernel

private theorem partitionGroup031_leaf06 : FlatLead.scan partitionIndexCheck 30240 80 = true := by
  decide +kernel

private theorem partitionGroup031_leaf07 : FlatLead.scan partitionIndexCheck 30320 80 = true := by
  decide +kernel

private theorem partitionGroup031_leaf08 : FlatLead.scan partitionIndexCheck 30400 80 = true := by
  decide +kernel

private theorem partitionGroup031_leaf09 : FlatLead.scan partitionIndexCheck 30480 80 = true := by
  decide +kernel

private theorem partitionGroup031_leaf10 : FlatLead.scan partitionIndexCheck 30560 80 = true := by
  decide +kernel

private theorem partitionGroup031_leaf11 : FlatLead.scan partitionIndexCheck 30640 80 = true := by
  decide +kernel

theorem partitionGroup031 : FlatLead.scan partitionIndexCheck 29760 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 29760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 29760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 29760) (left := 80) (right := 160)
    partitionGroup031_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 29840) (left := 80) (right := 80)
    partitionGroup031_leaf01 partitionGroup031_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 30000) (left := 80) (right := 160)
    partitionGroup031_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 30080) (left := 80) (right := 80)
    partitionGroup031_leaf04 partitionGroup031_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 30240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 30240) (left := 80) (right := 160)
    partitionGroup031_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 30320) (left := 80) (right := 80)
    partitionGroup031_leaf07 partitionGroup031_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 30480) (left := 80) (right := 160)
    partitionGroup031_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 30560) (left := 80) (right := 80)
    partitionGroup031_leaf10 partitionGroup031_leaf11))))

end Elkies28.FinalProof
