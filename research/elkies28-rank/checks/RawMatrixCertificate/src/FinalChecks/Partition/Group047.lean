import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup047_leaf00 : FlatLead.scan partitionIndexCheck 45120 80 = true := by
  decide +kernel

private theorem partitionGroup047_leaf01 : FlatLead.scan partitionIndexCheck 45200 80 = true := by
  decide +kernel

private theorem partitionGroup047_leaf02 : FlatLead.scan partitionIndexCheck 45280 80 = true := by
  decide +kernel

private theorem partitionGroup047_leaf03 : FlatLead.scan partitionIndexCheck 45360 80 = true := by
  decide +kernel

private theorem partitionGroup047_leaf04 : FlatLead.scan partitionIndexCheck 45440 80 = true := by
  decide +kernel

private theorem partitionGroup047_leaf05 : FlatLead.scan partitionIndexCheck 45520 80 = true := by
  decide +kernel

private theorem partitionGroup047_leaf06 : FlatLead.scan partitionIndexCheck 45600 80 = true := by
  decide +kernel

private theorem partitionGroup047_leaf07 : FlatLead.scan partitionIndexCheck 45680 80 = true := by
  decide +kernel

private theorem partitionGroup047_leaf08 : FlatLead.scan partitionIndexCheck 45760 80 = true := by
  decide +kernel

private theorem partitionGroup047_leaf09 : FlatLead.scan partitionIndexCheck 45840 80 = true := by
  decide +kernel

private theorem partitionGroup047_leaf10 : FlatLead.scan partitionIndexCheck 45920 80 = true := by
  decide +kernel

private theorem partitionGroup047_leaf11 : FlatLead.scan partitionIndexCheck 46000 80 = true := by
  decide +kernel

theorem partitionGroup047 : FlatLead.scan partitionIndexCheck 45120 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 45120) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 45120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 45120) (left := 80) (right := 160)
    partitionGroup047_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 45200) (left := 80) (right := 80)
    partitionGroup047_leaf01 partitionGroup047_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 45360) (left := 80) (right := 160)
    partitionGroup047_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 45440) (left := 80) (right := 80)
    partitionGroup047_leaf04 partitionGroup047_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 45600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 45600) (left := 80) (right := 160)
    partitionGroup047_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 45680) (left := 80) (right := 80)
    partitionGroup047_leaf07 partitionGroup047_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 45840) (left := 80) (right := 160)
    partitionGroup047_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 45920) (left := 80) (right := 80)
    partitionGroup047_leaf10 partitionGroup047_leaf11))))

end Elkies28.FinalProof
