import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup012_leaf00 : FlatLead.scan partitionIndexCheck 11520 80 = true := by
  decide +kernel

private theorem partitionGroup012_leaf01 : FlatLead.scan partitionIndexCheck 11600 80 = true := by
  decide +kernel

private theorem partitionGroup012_leaf02 : FlatLead.scan partitionIndexCheck 11680 80 = true := by
  decide +kernel

private theorem partitionGroup012_leaf03 : FlatLead.scan partitionIndexCheck 11760 80 = true := by
  decide +kernel

private theorem partitionGroup012_leaf04 : FlatLead.scan partitionIndexCheck 11840 80 = true := by
  decide +kernel

private theorem partitionGroup012_leaf05 : FlatLead.scan partitionIndexCheck 11920 80 = true := by
  decide +kernel

private theorem partitionGroup012_leaf06 : FlatLead.scan partitionIndexCheck 12000 80 = true := by
  decide +kernel

private theorem partitionGroup012_leaf07 : FlatLead.scan partitionIndexCheck 12080 80 = true := by
  decide +kernel

private theorem partitionGroup012_leaf08 : FlatLead.scan partitionIndexCheck 12160 80 = true := by
  decide +kernel

private theorem partitionGroup012_leaf09 : FlatLead.scan partitionIndexCheck 12240 80 = true := by
  decide +kernel

private theorem partitionGroup012_leaf10 : FlatLead.scan partitionIndexCheck 12320 80 = true := by
  decide +kernel

private theorem partitionGroup012_leaf11 : FlatLead.scan partitionIndexCheck 12400 80 = true := by
  decide +kernel

theorem partitionGroup012 : FlatLead.scan partitionIndexCheck 11520 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 11520) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 11520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 11520) (left := 80) (right := 160)
    partitionGroup012_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 11600) (left := 80) (right := 80)
    partitionGroup012_leaf01 partitionGroup012_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 11760) (left := 80) (right := 160)
    partitionGroup012_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 11840) (left := 80) (right := 80)
    partitionGroup012_leaf04 partitionGroup012_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 12000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 12000) (left := 80) (right := 160)
    partitionGroup012_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 12080) (left := 80) (right := 80)
    partitionGroup012_leaf07 partitionGroup012_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 12240) (left := 80) (right := 160)
    partitionGroup012_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 12320) (left := 80) (right := 80)
    partitionGroup012_leaf10 partitionGroup012_leaf11))))

end Elkies28.FinalProof
