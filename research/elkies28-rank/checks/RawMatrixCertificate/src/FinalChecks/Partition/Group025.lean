import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup025_leaf00 : FlatLead.scan partitionIndexCheck 24000 80 = true := by
  decide +kernel

private theorem partitionGroup025_leaf01 : FlatLead.scan partitionIndexCheck 24080 80 = true := by
  decide +kernel

private theorem partitionGroup025_leaf02 : FlatLead.scan partitionIndexCheck 24160 80 = true := by
  decide +kernel

private theorem partitionGroup025_leaf03 : FlatLead.scan partitionIndexCheck 24240 80 = true := by
  decide +kernel

private theorem partitionGroup025_leaf04 : FlatLead.scan partitionIndexCheck 24320 80 = true := by
  decide +kernel

private theorem partitionGroup025_leaf05 : FlatLead.scan partitionIndexCheck 24400 80 = true := by
  decide +kernel

private theorem partitionGroup025_leaf06 : FlatLead.scan partitionIndexCheck 24480 80 = true := by
  decide +kernel

private theorem partitionGroup025_leaf07 : FlatLead.scan partitionIndexCheck 24560 80 = true := by
  decide +kernel

private theorem partitionGroup025_leaf08 : FlatLead.scan partitionIndexCheck 24640 80 = true := by
  decide +kernel

private theorem partitionGroup025_leaf09 : FlatLead.scan partitionIndexCheck 24720 80 = true := by
  decide +kernel

private theorem partitionGroup025_leaf10 : FlatLead.scan partitionIndexCheck 24800 80 = true := by
  decide +kernel

private theorem partitionGroup025_leaf11 : FlatLead.scan partitionIndexCheck 24880 80 = true := by
  decide +kernel

theorem partitionGroup025 : FlatLead.scan partitionIndexCheck 24000 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 24000) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 24000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 24000) (left := 80) (right := 160)
    partitionGroup025_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 24080) (left := 80) (right := 80)
    partitionGroup025_leaf01 partitionGroup025_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 24240) (left := 80) (right := 160)
    partitionGroup025_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 24320) (left := 80) (right := 80)
    partitionGroup025_leaf04 partitionGroup025_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 24480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 24480) (left := 80) (right := 160)
    partitionGroup025_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 24560) (left := 80) (right := 80)
    partitionGroup025_leaf07 partitionGroup025_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 24720) (left := 80) (right := 160)
    partitionGroup025_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 24800) (left := 80) (right := 80)
    partitionGroup025_leaf10 partitionGroup025_leaf11))))

end Elkies28.FinalProof
