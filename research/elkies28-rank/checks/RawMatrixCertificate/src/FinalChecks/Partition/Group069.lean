import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup069_leaf00 : FlatLead.scan partitionIndexCheck 66240 80 = true := by
  decide +kernel

private theorem partitionGroup069_leaf01 : FlatLead.scan partitionIndexCheck 66320 80 = true := by
  decide +kernel

private theorem partitionGroup069_leaf02 : FlatLead.scan partitionIndexCheck 66400 80 = true := by
  decide +kernel

private theorem partitionGroup069_leaf03 : FlatLead.scan partitionIndexCheck 66480 80 = true := by
  decide +kernel

private theorem partitionGroup069_leaf04 : FlatLead.scan partitionIndexCheck 66560 80 = true := by
  decide +kernel

private theorem partitionGroup069_leaf05 : FlatLead.scan partitionIndexCheck 66640 80 = true := by
  decide +kernel

private theorem partitionGroup069_leaf06 : FlatLead.scan partitionIndexCheck 66720 80 = true := by
  decide +kernel

private theorem partitionGroup069_leaf07 : FlatLead.scan partitionIndexCheck 66800 80 = true := by
  decide +kernel

private theorem partitionGroup069_leaf08 : FlatLead.scan partitionIndexCheck 66880 80 = true := by
  decide +kernel

private theorem partitionGroup069_leaf09 : FlatLead.scan partitionIndexCheck 66960 80 = true := by
  decide +kernel

private theorem partitionGroup069_leaf10 : FlatLead.scan partitionIndexCheck 67040 80 = true := by
  decide +kernel

private theorem partitionGroup069_leaf11 : FlatLead.scan partitionIndexCheck 67120 80 = true := by
  decide +kernel

theorem partitionGroup069 : FlatLead.scan partitionIndexCheck 66240 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 66240) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 66240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 66240) (left := 80) (right := 160)
    partitionGroup069_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 66320) (left := 80) (right := 80)
    partitionGroup069_leaf01 partitionGroup069_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 66480) (left := 80) (right := 160)
    partitionGroup069_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 66560) (left := 80) (right := 80)
    partitionGroup069_leaf04 partitionGroup069_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 66720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 66720) (left := 80) (right := 160)
    partitionGroup069_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 66800) (left := 80) (right := 80)
    partitionGroup069_leaf07 partitionGroup069_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 66960) (left := 80) (right := 160)
    partitionGroup069_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 67040) (left := 80) (right := 80)
    partitionGroup069_leaf10 partitionGroup069_leaf11))))

end Elkies28.FinalProof
