import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup009_leaf00 : FlatLead.scan partitionIndexCheck 8640 80 = true := by
  decide +kernel

private theorem partitionGroup009_leaf01 : FlatLead.scan partitionIndexCheck 8720 80 = true := by
  decide +kernel

private theorem partitionGroup009_leaf02 : FlatLead.scan partitionIndexCheck 8800 80 = true := by
  decide +kernel

private theorem partitionGroup009_leaf03 : FlatLead.scan partitionIndexCheck 8880 80 = true := by
  decide +kernel

private theorem partitionGroup009_leaf04 : FlatLead.scan partitionIndexCheck 8960 80 = true := by
  decide +kernel

private theorem partitionGroup009_leaf05 : FlatLead.scan partitionIndexCheck 9040 80 = true := by
  decide +kernel

private theorem partitionGroup009_leaf06 : FlatLead.scan partitionIndexCheck 9120 80 = true := by
  decide +kernel

private theorem partitionGroup009_leaf07 : FlatLead.scan partitionIndexCheck 9200 80 = true := by
  decide +kernel

private theorem partitionGroup009_leaf08 : FlatLead.scan partitionIndexCheck 9280 80 = true := by
  decide +kernel

private theorem partitionGroup009_leaf09 : FlatLead.scan partitionIndexCheck 9360 80 = true := by
  decide +kernel

private theorem partitionGroup009_leaf10 : FlatLead.scan partitionIndexCheck 9440 80 = true := by
  decide +kernel

private theorem partitionGroup009_leaf11 : FlatLead.scan partitionIndexCheck 9520 80 = true := by
  decide +kernel

theorem partitionGroup009 : FlatLead.scan partitionIndexCheck 8640 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 8640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 8640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 8640) (left := 80) (right := 160)
    partitionGroup009_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 8720) (left := 80) (right := 80)
    partitionGroup009_leaf01 partitionGroup009_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 8880) (left := 80) (right := 160)
    partitionGroup009_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 8960) (left := 80) (right := 80)
    partitionGroup009_leaf04 partitionGroup009_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 9120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 9120) (left := 80) (right := 160)
    partitionGroup009_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 9200) (left := 80) (right := 80)
    partitionGroup009_leaf07 partitionGroup009_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 9360) (left := 80) (right := 160)
    partitionGroup009_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 9440) (left := 80) (right := 80)
    partitionGroup009_leaf10 partitionGroup009_leaf11))))

end Elkies28.FinalProof
