import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup096_leaf00 : FlatLead.scan partitionIndexCheck 92160 80 = true := by
  decide +kernel

private theorem partitionGroup096_leaf01 : FlatLead.scan partitionIndexCheck 92240 80 = true := by
  decide +kernel

private theorem partitionGroup096_leaf02 : FlatLead.scan partitionIndexCheck 92320 80 = true := by
  decide +kernel

private theorem partitionGroup096_leaf03 : FlatLead.scan partitionIndexCheck 92400 80 = true := by
  decide +kernel

private theorem partitionGroup096_leaf04 : FlatLead.scan partitionIndexCheck 92480 80 = true := by
  decide +kernel

private theorem partitionGroup096_leaf05 : FlatLead.scan partitionIndexCheck 92560 78 = true := by
  decide +kernel

theorem partitionGroup096 : FlatLead.scan partitionIndexCheck 92160 478 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 92160) (left := 240) (right := 238)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 92160) (left := 80) (right := 160)
    partitionGroup096_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 92240) (left := 80) (right := 80)
    partitionGroup096_leaf01 partitionGroup096_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 92400) (left := 80) (right := 158)
    partitionGroup096_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 92480) (left := 80) (right := 78)
    partitionGroup096_leaf04 partitionGroup096_leaf05)))

end Elkies28.FinalProof
