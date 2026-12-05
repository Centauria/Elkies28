import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup003_leaf00 : FlatLead.scan partitionIndexCheck 2880 80 = true := by
  decide +kernel

private theorem partitionGroup003_leaf01 : FlatLead.scan partitionIndexCheck 2960 80 = true := by
  decide +kernel

private theorem partitionGroup003_leaf02 : FlatLead.scan partitionIndexCheck 3040 80 = true := by
  decide +kernel

private theorem partitionGroup003_leaf03 : FlatLead.scan partitionIndexCheck 3120 80 = true := by
  decide +kernel

private theorem partitionGroup003_leaf04 : FlatLead.scan partitionIndexCheck 3200 80 = true := by
  decide +kernel

private theorem partitionGroup003_leaf05 : FlatLead.scan partitionIndexCheck 3280 80 = true := by
  decide +kernel

private theorem partitionGroup003_leaf06 : FlatLead.scan partitionIndexCheck 3360 80 = true := by
  decide +kernel

private theorem partitionGroup003_leaf07 : FlatLead.scan partitionIndexCheck 3440 80 = true := by
  decide +kernel

private theorem partitionGroup003_leaf08 : FlatLead.scan partitionIndexCheck 3520 80 = true := by
  decide +kernel

private theorem partitionGroup003_leaf09 : FlatLead.scan partitionIndexCheck 3600 80 = true := by
  decide +kernel

private theorem partitionGroup003_leaf10 : FlatLead.scan partitionIndexCheck 3680 80 = true := by
  decide +kernel

private theorem partitionGroup003_leaf11 : FlatLead.scan partitionIndexCheck 3760 80 = true := by
  decide +kernel

theorem partitionGroup003 : FlatLead.scan partitionIndexCheck 2880 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 2880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 2880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 2880) (left := 80) (right := 160)
    partitionGroup003_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 2960) (left := 80) (right := 80)
    partitionGroup003_leaf01 partitionGroup003_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 3120) (left := 80) (right := 160)
    partitionGroup003_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 3200) (left := 80) (right := 80)
    partitionGroup003_leaf04 partitionGroup003_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 3360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 3360) (left := 80) (right := 160)
    partitionGroup003_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 3440) (left := 80) (right := 80)
    partitionGroup003_leaf07 partitionGroup003_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 3600) (left := 80) (right := 160)
    partitionGroup003_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 3680) (left := 80) (right := 80)
    partitionGroup003_leaf10 partitionGroup003_leaf11))))

end Elkies28.FinalProof
