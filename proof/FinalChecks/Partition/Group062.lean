import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup062_leaf00 : FlatLead.scan partitionIndexCheck 59520 80 = true := by
  decide +kernel

private theorem partitionGroup062_leaf01 : FlatLead.scan partitionIndexCheck 59600 80 = true := by
  decide +kernel

private theorem partitionGroup062_leaf02 : FlatLead.scan partitionIndexCheck 59680 80 = true := by
  decide +kernel

private theorem partitionGroup062_leaf03 : FlatLead.scan partitionIndexCheck 59760 80 = true := by
  decide +kernel

private theorem partitionGroup062_leaf04 : FlatLead.scan partitionIndexCheck 59840 80 = true := by
  decide +kernel

private theorem partitionGroup062_leaf05 : FlatLead.scan partitionIndexCheck 59920 80 = true := by
  decide +kernel

private theorem partitionGroup062_leaf06 : FlatLead.scan partitionIndexCheck 60000 80 = true := by
  decide +kernel

private theorem partitionGroup062_leaf07 : FlatLead.scan partitionIndexCheck 60080 80 = true := by
  decide +kernel

private theorem partitionGroup062_leaf08 : FlatLead.scan partitionIndexCheck 60160 80 = true := by
  decide +kernel

private theorem partitionGroup062_leaf09 : FlatLead.scan partitionIndexCheck 60240 80 = true := by
  decide +kernel

private theorem partitionGroup062_leaf10 : FlatLead.scan partitionIndexCheck 60320 80 = true := by
  decide +kernel

private theorem partitionGroup062_leaf11 : FlatLead.scan partitionIndexCheck 60400 80 = true := by
  decide +kernel

theorem partitionGroup062 : FlatLead.scan partitionIndexCheck 59520 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 59520) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 59520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 59520) (left := 80) (right := 160)
    partitionGroup062_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 59600) (left := 80) (right := 80)
    partitionGroup062_leaf01 partitionGroup062_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 59760) (left := 80) (right := 160)
    partitionGroup062_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 59840) (left := 80) (right := 80)
    partitionGroup062_leaf04 partitionGroup062_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 60000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 60000) (left := 80) (right := 160)
    partitionGroup062_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 60080) (left := 80) (right := 80)
    partitionGroup062_leaf07 partitionGroup062_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 60240) (left := 80) (right := 160)
    partitionGroup062_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 60320) (left := 80) (right := 80)
    partitionGroup062_leaf10 partitionGroup062_leaf11))))

end Elkies28.FinalProof
