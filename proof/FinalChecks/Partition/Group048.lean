import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup048_leaf00 : FlatLead.scan partitionIndexCheck 46080 80 = true := by
  decide +kernel

private theorem partitionGroup048_leaf01 : FlatLead.scan partitionIndexCheck 46160 80 = true := by
  decide +kernel

private theorem partitionGroup048_leaf02 : FlatLead.scan partitionIndexCheck 46240 80 = true := by
  decide +kernel

private theorem partitionGroup048_leaf03 : FlatLead.scan partitionIndexCheck 46320 80 = true := by
  decide +kernel

private theorem partitionGroup048_leaf04 : FlatLead.scan partitionIndexCheck 46400 80 = true := by
  decide +kernel

private theorem partitionGroup048_leaf05 : FlatLead.scan partitionIndexCheck 46480 80 = true := by
  decide +kernel

private theorem partitionGroup048_leaf06 : FlatLead.scan partitionIndexCheck 46560 80 = true := by
  decide +kernel

private theorem partitionGroup048_leaf07 : FlatLead.scan partitionIndexCheck 46640 80 = true := by
  decide +kernel

private theorem partitionGroup048_leaf08 : FlatLead.scan partitionIndexCheck 46720 80 = true := by
  decide +kernel

private theorem partitionGroup048_leaf09 : FlatLead.scan partitionIndexCheck 46800 80 = true := by
  decide +kernel

private theorem partitionGroup048_leaf10 : FlatLead.scan partitionIndexCheck 46880 80 = true := by
  decide +kernel

private theorem partitionGroup048_leaf11 : FlatLead.scan partitionIndexCheck 46960 80 = true := by
  decide +kernel

theorem partitionGroup048 : FlatLead.scan partitionIndexCheck 46080 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 46080) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 46080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 46080) (left := 80) (right := 160)
    partitionGroup048_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 46160) (left := 80) (right := 80)
    partitionGroup048_leaf01 partitionGroup048_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 46320) (left := 80) (right := 160)
    partitionGroup048_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 46400) (left := 80) (right := 80)
    partitionGroup048_leaf04 partitionGroup048_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 46560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 46560) (left := 80) (right := 160)
    partitionGroup048_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 46640) (left := 80) (right := 80)
    partitionGroup048_leaf07 partitionGroup048_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 46800) (left := 80) (right := 160)
    partitionGroup048_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 46880) (left := 80) (right := 80)
    partitionGroup048_leaf10 partitionGroup048_leaf11))))

end Elkies28.FinalProof
