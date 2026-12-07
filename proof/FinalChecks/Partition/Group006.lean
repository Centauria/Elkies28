import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup006_leaf00 : FlatLead.scan partitionIndexCheck 5760 80 = true := by
  decide +kernel

private theorem partitionGroup006_leaf01 : FlatLead.scan partitionIndexCheck 5840 80 = true := by
  decide +kernel

private theorem partitionGroup006_leaf02 : FlatLead.scan partitionIndexCheck 5920 80 = true := by
  decide +kernel

private theorem partitionGroup006_leaf03 : FlatLead.scan partitionIndexCheck 6000 80 = true := by
  decide +kernel

private theorem partitionGroup006_leaf04 : FlatLead.scan partitionIndexCheck 6080 80 = true := by
  decide +kernel

private theorem partitionGroup006_leaf05 : FlatLead.scan partitionIndexCheck 6160 80 = true := by
  decide +kernel

private theorem partitionGroup006_leaf06 : FlatLead.scan partitionIndexCheck 6240 80 = true := by
  decide +kernel

private theorem partitionGroup006_leaf07 : FlatLead.scan partitionIndexCheck 6320 80 = true := by
  decide +kernel

private theorem partitionGroup006_leaf08 : FlatLead.scan partitionIndexCheck 6400 80 = true := by
  decide +kernel

private theorem partitionGroup006_leaf09 : FlatLead.scan partitionIndexCheck 6480 80 = true := by
  decide +kernel

private theorem partitionGroup006_leaf10 : FlatLead.scan partitionIndexCheck 6560 80 = true := by
  decide +kernel

private theorem partitionGroup006_leaf11 : FlatLead.scan partitionIndexCheck 6640 80 = true := by
  decide +kernel

theorem partitionGroup006 : FlatLead.scan partitionIndexCheck 5760 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 5760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 5760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 5760) (left := 80) (right := 160)
    partitionGroup006_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 5840) (left := 80) (right := 80)
    partitionGroup006_leaf01 partitionGroup006_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 6000) (left := 80) (right := 160)
    partitionGroup006_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 6080) (left := 80) (right := 80)
    partitionGroup006_leaf04 partitionGroup006_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 6240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 6240) (left := 80) (right := 160)
    partitionGroup006_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 6320) (left := 80) (right := 80)
    partitionGroup006_leaf07 partitionGroup006_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 6480) (left := 80) (right := 160)
    partitionGroup006_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 6560) (left := 80) (right := 80)
    partitionGroup006_leaf10 partitionGroup006_leaf11))))

end Elkies28.FinalProof
