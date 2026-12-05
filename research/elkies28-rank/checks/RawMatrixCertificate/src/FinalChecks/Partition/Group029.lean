import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup029_leaf00 : FlatLead.scan partitionIndexCheck 27840 80 = true := by
  decide +kernel

private theorem partitionGroup029_leaf01 : FlatLead.scan partitionIndexCheck 27920 80 = true := by
  decide +kernel

private theorem partitionGroup029_leaf02 : FlatLead.scan partitionIndexCheck 28000 80 = true := by
  decide +kernel

private theorem partitionGroup029_leaf03 : FlatLead.scan partitionIndexCheck 28080 80 = true := by
  decide +kernel

private theorem partitionGroup029_leaf04 : FlatLead.scan partitionIndexCheck 28160 80 = true := by
  decide +kernel

private theorem partitionGroup029_leaf05 : FlatLead.scan partitionIndexCheck 28240 80 = true := by
  decide +kernel

private theorem partitionGroup029_leaf06 : FlatLead.scan partitionIndexCheck 28320 80 = true := by
  decide +kernel

private theorem partitionGroup029_leaf07 : FlatLead.scan partitionIndexCheck 28400 80 = true := by
  decide +kernel

private theorem partitionGroup029_leaf08 : FlatLead.scan partitionIndexCheck 28480 80 = true := by
  decide +kernel

private theorem partitionGroup029_leaf09 : FlatLead.scan partitionIndexCheck 28560 80 = true := by
  decide +kernel

private theorem partitionGroup029_leaf10 : FlatLead.scan partitionIndexCheck 28640 80 = true := by
  decide +kernel

private theorem partitionGroup029_leaf11 : FlatLead.scan partitionIndexCheck 28720 80 = true := by
  decide +kernel

theorem partitionGroup029 : FlatLead.scan partitionIndexCheck 27840 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 27840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 27840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 27840) (left := 80) (right := 160)
    partitionGroup029_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 27920) (left := 80) (right := 80)
    partitionGroup029_leaf01 partitionGroup029_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 28080) (left := 80) (right := 160)
    partitionGroup029_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 28160) (left := 80) (right := 80)
    partitionGroup029_leaf04 partitionGroup029_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 28320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 28320) (left := 80) (right := 160)
    partitionGroup029_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 28400) (left := 80) (right := 80)
    partitionGroup029_leaf07 partitionGroup029_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 28560) (left := 80) (right := 160)
    partitionGroup029_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 28640) (left := 80) (right := 80)
    partitionGroup029_leaf10 partitionGroup029_leaf11))))

end Elkies28.FinalProof
