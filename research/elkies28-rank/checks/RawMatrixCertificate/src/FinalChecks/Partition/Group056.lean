import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup056_leaf00 : FlatLead.scan partitionIndexCheck 53760 80 = true := by
  decide +kernel

private theorem partitionGroup056_leaf01 : FlatLead.scan partitionIndexCheck 53840 80 = true := by
  decide +kernel

private theorem partitionGroup056_leaf02 : FlatLead.scan partitionIndexCheck 53920 80 = true := by
  decide +kernel

private theorem partitionGroup056_leaf03 : FlatLead.scan partitionIndexCheck 54000 80 = true := by
  decide +kernel

private theorem partitionGroup056_leaf04 : FlatLead.scan partitionIndexCheck 54080 80 = true := by
  decide +kernel

private theorem partitionGroup056_leaf05 : FlatLead.scan partitionIndexCheck 54160 80 = true := by
  decide +kernel

private theorem partitionGroup056_leaf06 : FlatLead.scan partitionIndexCheck 54240 80 = true := by
  decide +kernel

private theorem partitionGroup056_leaf07 : FlatLead.scan partitionIndexCheck 54320 80 = true := by
  decide +kernel

private theorem partitionGroup056_leaf08 : FlatLead.scan partitionIndexCheck 54400 80 = true := by
  decide +kernel

private theorem partitionGroup056_leaf09 : FlatLead.scan partitionIndexCheck 54480 80 = true := by
  decide +kernel

private theorem partitionGroup056_leaf10 : FlatLead.scan partitionIndexCheck 54560 80 = true := by
  decide +kernel

private theorem partitionGroup056_leaf11 : FlatLead.scan partitionIndexCheck 54640 80 = true := by
  decide +kernel

theorem partitionGroup056 : FlatLead.scan partitionIndexCheck 53760 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 53760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 53760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 53760) (left := 80) (right := 160)
    partitionGroup056_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 53840) (left := 80) (right := 80)
    partitionGroup056_leaf01 partitionGroup056_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 54000) (left := 80) (right := 160)
    partitionGroup056_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 54080) (left := 80) (right := 80)
    partitionGroup056_leaf04 partitionGroup056_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 54240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 54240) (left := 80) (right := 160)
    partitionGroup056_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 54320) (left := 80) (right := 80)
    partitionGroup056_leaf07 partitionGroup056_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 54480) (left := 80) (right := 160)
    partitionGroup056_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 54560) (left := 80) (right := 80)
    partitionGroup056_leaf10 partitionGroup056_leaf11))))

end Elkies28.FinalProof
