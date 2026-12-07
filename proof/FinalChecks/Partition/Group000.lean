import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup000_leaf00 : FlatLead.scan partitionIndexCheck 0 80 = true := by
  decide +kernel

private theorem partitionGroup000_leaf01 : FlatLead.scan partitionIndexCheck 80 80 = true := by
  decide +kernel

private theorem partitionGroup000_leaf02 : FlatLead.scan partitionIndexCheck 160 80 = true := by
  decide +kernel

private theorem partitionGroup000_leaf03 : FlatLead.scan partitionIndexCheck 240 80 = true := by
  decide +kernel

private theorem partitionGroup000_leaf04 : FlatLead.scan partitionIndexCheck 320 80 = true := by
  decide +kernel

private theorem partitionGroup000_leaf05 : FlatLead.scan partitionIndexCheck 400 80 = true := by
  decide +kernel

private theorem partitionGroup000_leaf06 : FlatLead.scan partitionIndexCheck 480 80 = true := by
  decide +kernel

private theorem partitionGroup000_leaf07 : FlatLead.scan partitionIndexCheck 560 80 = true := by
  decide +kernel

private theorem partitionGroup000_leaf08 : FlatLead.scan partitionIndexCheck 640 80 = true := by
  decide +kernel

private theorem partitionGroup000_leaf09 : FlatLead.scan partitionIndexCheck 720 80 = true := by
  decide +kernel

private theorem partitionGroup000_leaf10 : FlatLead.scan partitionIndexCheck 800 80 = true := by
  decide +kernel

private theorem partitionGroup000_leaf11 : FlatLead.scan partitionIndexCheck 880 80 = true := by
  decide +kernel

theorem partitionGroup000 : FlatLead.scan partitionIndexCheck 0 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 0) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 0) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 0) (left := 80) (right := 160)
    partitionGroup000_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 80) (left := 80) (right := 80)
    partitionGroup000_leaf01 partitionGroup000_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 240) (left := 80) (right := 160)
    partitionGroup000_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 320) (left := 80) (right := 80)
    partitionGroup000_leaf04 partitionGroup000_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 480) (left := 80) (right := 160)
    partitionGroup000_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 560) (left := 80) (right := 80)
    partitionGroup000_leaf07 partitionGroup000_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 720) (left := 80) (right := 160)
    partitionGroup000_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 800) (left := 80) (right := 80)
    partitionGroup000_leaf10 partitionGroup000_leaf11))))

end Elkies28.FinalProof
