import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup032_leaf00 : FlatLead.scan partitionIndexCheck 30720 80 = true := by
  decide +kernel

private theorem partitionGroup032_leaf01 : FlatLead.scan partitionIndexCheck 30800 80 = true := by
  decide +kernel

private theorem partitionGroup032_leaf02 : FlatLead.scan partitionIndexCheck 30880 80 = true := by
  decide +kernel

private theorem partitionGroup032_leaf03 : FlatLead.scan partitionIndexCheck 30960 80 = true := by
  decide +kernel

private theorem partitionGroup032_leaf04 : FlatLead.scan partitionIndexCheck 31040 80 = true := by
  decide +kernel

private theorem partitionGroup032_leaf05 : FlatLead.scan partitionIndexCheck 31120 80 = true := by
  decide +kernel

private theorem partitionGroup032_leaf06 : FlatLead.scan partitionIndexCheck 31200 80 = true := by
  decide +kernel

private theorem partitionGroup032_leaf07 : FlatLead.scan partitionIndexCheck 31280 80 = true := by
  decide +kernel

private theorem partitionGroup032_leaf08 : FlatLead.scan partitionIndexCheck 31360 80 = true := by
  decide +kernel

private theorem partitionGroup032_leaf09 : FlatLead.scan partitionIndexCheck 31440 80 = true := by
  decide +kernel

private theorem partitionGroup032_leaf10 : FlatLead.scan partitionIndexCheck 31520 80 = true := by
  decide +kernel

private theorem partitionGroup032_leaf11 : FlatLead.scan partitionIndexCheck 31600 80 = true := by
  decide +kernel

theorem partitionGroup032 : FlatLead.scan partitionIndexCheck 30720 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 30720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 30720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 30720) (left := 80) (right := 160)
    partitionGroup032_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 30800) (left := 80) (right := 80)
    partitionGroup032_leaf01 partitionGroup032_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 30960) (left := 80) (right := 160)
    partitionGroup032_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 31040) (left := 80) (right := 80)
    partitionGroup032_leaf04 partitionGroup032_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 31200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 31200) (left := 80) (right := 160)
    partitionGroup032_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 31280) (left := 80) (right := 80)
    partitionGroup032_leaf07 partitionGroup032_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 31440) (left := 80) (right := 160)
    partitionGroup032_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 31520) (left := 80) (right := 80)
    partitionGroup032_leaf10 partitionGroup032_leaf11))))

end Elkies28.FinalProof
