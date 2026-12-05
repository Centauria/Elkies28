import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup091_leaf00 : FlatLead.scan partitionIndexCheck 87360 80 = true := by
  decide +kernel

private theorem partitionGroup091_leaf01 : FlatLead.scan partitionIndexCheck 87440 80 = true := by
  decide +kernel

private theorem partitionGroup091_leaf02 : FlatLead.scan partitionIndexCheck 87520 80 = true := by
  decide +kernel

private theorem partitionGroup091_leaf03 : FlatLead.scan partitionIndexCheck 87600 80 = true := by
  decide +kernel

private theorem partitionGroup091_leaf04 : FlatLead.scan partitionIndexCheck 87680 80 = true := by
  decide +kernel

private theorem partitionGroup091_leaf05 : FlatLead.scan partitionIndexCheck 87760 80 = true := by
  decide +kernel

private theorem partitionGroup091_leaf06 : FlatLead.scan partitionIndexCheck 87840 80 = true := by
  decide +kernel

private theorem partitionGroup091_leaf07 : FlatLead.scan partitionIndexCheck 87920 80 = true := by
  decide +kernel

private theorem partitionGroup091_leaf08 : FlatLead.scan partitionIndexCheck 88000 80 = true := by
  decide +kernel

private theorem partitionGroup091_leaf09 : FlatLead.scan partitionIndexCheck 88080 80 = true := by
  decide +kernel

private theorem partitionGroup091_leaf10 : FlatLead.scan partitionIndexCheck 88160 80 = true := by
  decide +kernel

private theorem partitionGroup091_leaf11 : FlatLead.scan partitionIndexCheck 88240 80 = true := by
  decide +kernel

theorem partitionGroup091 : FlatLead.scan partitionIndexCheck 87360 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 87360) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 87360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 87360) (left := 80) (right := 160)
    partitionGroup091_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 87440) (left := 80) (right := 80)
    partitionGroup091_leaf01 partitionGroup091_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 87600) (left := 80) (right := 160)
    partitionGroup091_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 87680) (left := 80) (right := 80)
    partitionGroup091_leaf04 partitionGroup091_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 87840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 87840) (left := 80) (right := 160)
    partitionGroup091_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 87920) (left := 80) (right := 80)
    partitionGroup091_leaf07 partitionGroup091_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 88080) (left := 80) (right := 160)
    partitionGroup091_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 88160) (left := 80) (right := 80)
    partitionGroup091_leaf10 partitionGroup091_leaf11))))

end Elkies28.FinalProof
