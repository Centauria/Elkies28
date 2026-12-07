import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup089_leaf00 : FlatLead.scan partitionIndexCheck 85440 80 = true := by
  decide +kernel

private theorem partitionGroup089_leaf01 : FlatLead.scan partitionIndexCheck 85520 80 = true := by
  decide +kernel

private theorem partitionGroup089_leaf02 : FlatLead.scan partitionIndexCheck 85600 80 = true := by
  decide +kernel

private theorem partitionGroup089_leaf03 : FlatLead.scan partitionIndexCheck 85680 80 = true := by
  decide +kernel

private theorem partitionGroup089_leaf04 : FlatLead.scan partitionIndexCheck 85760 80 = true := by
  decide +kernel

private theorem partitionGroup089_leaf05 : FlatLead.scan partitionIndexCheck 85840 80 = true := by
  decide +kernel

private theorem partitionGroup089_leaf06 : FlatLead.scan partitionIndexCheck 85920 80 = true := by
  decide +kernel

private theorem partitionGroup089_leaf07 : FlatLead.scan partitionIndexCheck 86000 80 = true := by
  decide +kernel

private theorem partitionGroup089_leaf08 : FlatLead.scan partitionIndexCheck 86080 80 = true := by
  decide +kernel

private theorem partitionGroup089_leaf09 : FlatLead.scan partitionIndexCheck 86160 80 = true := by
  decide +kernel

private theorem partitionGroup089_leaf10 : FlatLead.scan partitionIndexCheck 86240 80 = true := by
  decide +kernel

private theorem partitionGroup089_leaf11 : FlatLead.scan partitionIndexCheck 86320 80 = true := by
  decide +kernel

theorem partitionGroup089 : FlatLead.scan partitionIndexCheck 85440 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 85440) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 85440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 85440) (left := 80) (right := 160)
    partitionGroup089_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 85520) (left := 80) (right := 80)
    partitionGroup089_leaf01 partitionGroup089_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 85680) (left := 80) (right := 160)
    partitionGroup089_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 85760) (left := 80) (right := 80)
    partitionGroup089_leaf04 partitionGroup089_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 85920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 85920) (left := 80) (right := 160)
    partitionGroup089_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 86000) (left := 80) (right := 80)
    partitionGroup089_leaf07 partitionGroup089_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 86160) (left := 80) (right := 160)
    partitionGroup089_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 86240) (left := 80) (right := 80)
    partitionGroup089_leaf10 partitionGroup089_leaf11))))

end Elkies28.FinalProof
