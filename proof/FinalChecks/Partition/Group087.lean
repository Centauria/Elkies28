import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup087_leaf00 : FlatLead.scan partitionIndexCheck 83520 80 = true := by
  decide +kernel

private theorem partitionGroup087_leaf01 : FlatLead.scan partitionIndexCheck 83600 80 = true := by
  decide +kernel

private theorem partitionGroup087_leaf02 : FlatLead.scan partitionIndexCheck 83680 80 = true := by
  decide +kernel

private theorem partitionGroup087_leaf03 : FlatLead.scan partitionIndexCheck 83760 80 = true := by
  decide +kernel

private theorem partitionGroup087_leaf04 : FlatLead.scan partitionIndexCheck 83840 80 = true := by
  decide +kernel

private theorem partitionGroup087_leaf05 : FlatLead.scan partitionIndexCheck 83920 80 = true := by
  decide +kernel

private theorem partitionGroup087_leaf06 : FlatLead.scan partitionIndexCheck 84000 80 = true := by
  decide +kernel

private theorem partitionGroup087_leaf07 : FlatLead.scan partitionIndexCheck 84080 80 = true := by
  decide +kernel

private theorem partitionGroup087_leaf08 : FlatLead.scan partitionIndexCheck 84160 80 = true := by
  decide +kernel

private theorem partitionGroup087_leaf09 : FlatLead.scan partitionIndexCheck 84240 80 = true := by
  decide +kernel

private theorem partitionGroup087_leaf10 : FlatLead.scan partitionIndexCheck 84320 80 = true := by
  decide +kernel

private theorem partitionGroup087_leaf11 : FlatLead.scan partitionIndexCheck 84400 80 = true := by
  decide +kernel

theorem partitionGroup087 : FlatLead.scan partitionIndexCheck 83520 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 83520) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 83520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 83520) (left := 80) (right := 160)
    partitionGroup087_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 83600) (left := 80) (right := 80)
    partitionGroup087_leaf01 partitionGroup087_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 83760) (left := 80) (right := 160)
    partitionGroup087_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 83840) (left := 80) (right := 80)
    partitionGroup087_leaf04 partitionGroup087_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 84000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 84000) (left := 80) (right := 160)
    partitionGroup087_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 84080) (left := 80) (right := 80)
    partitionGroup087_leaf07 partitionGroup087_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 84240) (left := 80) (right := 160)
    partitionGroup087_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 84320) (left := 80) (right := 80)
    partitionGroup087_leaf10 partitionGroup087_leaf11))))

end Elkies28.FinalProof
