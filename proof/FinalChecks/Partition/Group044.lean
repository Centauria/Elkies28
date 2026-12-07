import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup044_leaf00 : FlatLead.scan partitionIndexCheck 42240 80 = true := by
  decide +kernel

private theorem partitionGroup044_leaf01 : FlatLead.scan partitionIndexCheck 42320 80 = true := by
  decide +kernel

private theorem partitionGroup044_leaf02 : FlatLead.scan partitionIndexCheck 42400 80 = true := by
  decide +kernel

private theorem partitionGroup044_leaf03 : FlatLead.scan partitionIndexCheck 42480 80 = true := by
  decide +kernel

private theorem partitionGroup044_leaf04 : FlatLead.scan partitionIndexCheck 42560 80 = true := by
  decide +kernel

private theorem partitionGroup044_leaf05 : FlatLead.scan partitionIndexCheck 42640 80 = true := by
  decide +kernel

private theorem partitionGroup044_leaf06 : FlatLead.scan partitionIndexCheck 42720 80 = true := by
  decide +kernel

private theorem partitionGroup044_leaf07 : FlatLead.scan partitionIndexCheck 42800 80 = true := by
  decide +kernel

private theorem partitionGroup044_leaf08 : FlatLead.scan partitionIndexCheck 42880 80 = true := by
  decide +kernel

private theorem partitionGroup044_leaf09 : FlatLead.scan partitionIndexCheck 42960 80 = true := by
  decide +kernel

private theorem partitionGroup044_leaf10 : FlatLead.scan partitionIndexCheck 43040 80 = true := by
  decide +kernel

private theorem partitionGroup044_leaf11 : FlatLead.scan partitionIndexCheck 43120 80 = true := by
  decide +kernel

theorem partitionGroup044 : FlatLead.scan partitionIndexCheck 42240 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 42240) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 42240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 42240) (left := 80) (right := 160)
    partitionGroup044_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 42320) (left := 80) (right := 80)
    partitionGroup044_leaf01 partitionGroup044_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 42480) (left := 80) (right := 160)
    partitionGroup044_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 42560) (left := 80) (right := 80)
    partitionGroup044_leaf04 partitionGroup044_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 42720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 42720) (left := 80) (right := 160)
    partitionGroup044_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 42800) (left := 80) (right := 80)
    partitionGroup044_leaf07 partitionGroup044_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 42960) (left := 80) (right := 160)
    partitionGroup044_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 43040) (left := 80) (right := 80)
    partitionGroup044_leaf10 partitionGroup044_leaf11))))

end Elkies28.FinalProof
