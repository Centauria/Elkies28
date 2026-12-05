import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup058_leaf00 : FlatLead.scan partitionIndexCheck 55680 80 = true := by
  decide +kernel

private theorem partitionGroup058_leaf01 : FlatLead.scan partitionIndexCheck 55760 80 = true := by
  decide +kernel

private theorem partitionGroup058_leaf02 : FlatLead.scan partitionIndexCheck 55840 80 = true := by
  decide +kernel

private theorem partitionGroup058_leaf03 : FlatLead.scan partitionIndexCheck 55920 80 = true := by
  decide +kernel

private theorem partitionGroup058_leaf04 : FlatLead.scan partitionIndexCheck 56000 80 = true := by
  decide +kernel

private theorem partitionGroup058_leaf05 : FlatLead.scan partitionIndexCheck 56080 80 = true := by
  decide +kernel

private theorem partitionGroup058_leaf06 : FlatLead.scan partitionIndexCheck 56160 80 = true := by
  decide +kernel

private theorem partitionGroup058_leaf07 : FlatLead.scan partitionIndexCheck 56240 80 = true := by
  decide +kernel

private theorem partitionGroup058_leaf08 : FlatLead.scan partitionIndexCheck 56320 80 = true := by
  decide +kernel

private theorem partitionGroup058_leaf09 : FlatLead.scan partitionIndexCheck 56400 80 = true := by
  decide +kernel

private theorem partitionGroup058_leaf10 : FlatLead.scan partitionIndexCheck 56480 80 = true := by
  decide +kernel

private theorem partitionGroup058_leaf11 : FlatLead.scan partitionIndexCheck 56560 80 = true := by
  decide +kernel

theorem partitionGroup058 : FlatLead.scan partitionIndexCheck 55680 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 55680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 55680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 55680) (left := 80) (right := 160)
    partitionGroup058_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 55760) (left := 80) (right := 80)
    partitionGroup058_leaf01 partitionGroup058_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 55920) (left := 80) (right := 160)
    partitionGroup058_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 56000) (left := 80) (right := 80)
    partitionGroup058_leaf04 partitionGroup058_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 56160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 56160) (left := 80) (right := 160)
    partitionGroup058_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 56240) (left := 80) (right := 80)
    partitionGroup058_leaf07 partitionGroup058_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 56400) (left := 80) (right := 160)
    partitionGroup058_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 56480) (left := 80) (right := 80)
    partitionGroup058_leaf10 partitionGroup058_leaf11))))

end Elkies28.FinalProof
