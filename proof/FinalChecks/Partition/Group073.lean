import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup073_leaf00 : FlatLead.scan partitionIndexCheck 70080 80 = true := by
  decide +kernel

private theorem partitionGroup073_leaf01 : FlatLead.scan partitionIndexCheck 70160 80 = true := by
  decide +kernel

private theorem partitionGroup073_leaf02 : FlatLead.scan partitionIndexCheck 70240 80 = true := by
  decide +kernel

private theorem partitionGroup073_leaf03 : FlatLead.scan partitionIndexCheck 70320 80 = true := by
  decide +kernel

private theorem partitionGroup073_leaf04 : FlatLead.scan partitionIndexCheck 70400 80 = true := by
  decide +kernel

private theorem partitionGroup073_leaf05 : FlatLead.scan partitionIndexCheck 70480 80 = true := by
  decide +kernel

private theorem partitionGroup073_leaf06 : FlatLead.scan partitionIndexCheck 70560 80 = true := by
  decide +kernel

private theorem partitionGroup073_leaf07 : FlatLead.scan partitionIndexCheck 70640 80 = true := by
  decide +kernel

private theorem partitionGroup073_leaf08 : FlatLead.scan partitionIndexCheck 70720 80 = true := by
  decide +kernel

private theorem partitionGroup073_leaf09 : FlatLead.scan partitionIndexCheck 70800 80 = true := by
  decide +kernel

private theorem partitionGroup073_leaf10 : FlatLead.scan partitionIndexCheck 70880 80 = true := by
  decide +kernel

private theorem partitionGroup073_leaf11 : FlatLead.scan partitionIndexCheck 70960 80 = true := by
  decide +kernel

theorem partitionGroup073 : FlatLead.scan partitionIndexCheck 70080 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 70080) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 70080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 70080) (left := 80) (right := 160)
    partitionGroup073_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 70160) (left := 80) (right := 80)
    partitionGroup073_leaf01 partitionGroup073_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 70320) (left := 80) (right := 160)
    partitionGroup073_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 70400) (left := 80) (right := 80)
    partitionGroup073_leaf04 partitionGroup073_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 70560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 70560) (left := 80) (right := 160)
    partitionGroup073_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 70640) (left := 80) (right := 80)
    partitionGroup073_leaf07 partitionGroup073_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 70800) (left := 80) (right := 160)
    partitionGroup073_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 70880) (left := 80) (right := 80)
    partitionGroup073_leaf10 partitionGroup073_leaf11))))

end Elkies28.FinalProof
