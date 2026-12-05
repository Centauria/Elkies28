import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup017_leaf00 : FlatLead.scan partitionIndexCheck 16320 80 = true := by
  decide +kernel

private theorem partitionGroup017_leaf01 : FlatLead.scan partitionIndexCheck 16400 80 = true := by
  decide +kernel

private theorem partitionGroup017_leaf02 : FlatLead.scan partitionIndexCheck 16480 80 = true := by
  decide +kernel

private theorem partitionGroup017_leaf03 : FlatLead.scan partitionIndexCheck 16560 80 = true := by
  decide +kernel

private theorem partitionGroup017_leaf04 : FlatLead.scan partitionIndexCheck 16640 80 = true := by
  decide +kernel

private theorem partitionGroup017_leaf05 : FlatLead.scan partitionIndexCheck 16720 80 = true := by
  decide +kernel

private theorem partitionGroup017_leaf06 : FlatLead.scan partitionIndexCheck 16800 80 = true := by
  decide +kernel

private theorem partitionGroup017_leaf07 : FlatLead.scan partitionIndexCheck 16880 80 = true := by
  decide +kernel

private theorem partitionGroup017_leaf08 : FlatLead.scan partitionIndexCheck 16960 80 = true := by
  decide +kernel

private theorem partitionGroup017_leaf09 : FlatLead.scan partitionIndexCheck 17040 80 = true := by
  decide +kernel

private theorem partitionGroup017_leaf10 : FlatLead.scan partitionIndexCheck 17120 80 = true := by
  decide +kernel

private theorem partitionGroup017_leaf11 : FlatLead.scan partitionIndexCheck 17200 80 = true := by
  decide +kernel

theorem partitionGroup017 : FlatLead.scan partitionIndexCheck 16320 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 16320) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 16320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 16320) (left := 80) (right := 160)
    partitionGroup017_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 16400) (left := 80) (right := 80)
    partitionGroup017_leaf01 partitionGroup017_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 16560) (left := 80) (right := 160)
    partitionGroup017_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 16640) (left := 80) (right := 80)
    partitionGroup017_leaf04 partitionGroup017_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 16800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 16800) (left := 80) (right := 160)
    partitionGroup017_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 16880) (left := 80) (right := 80)
    partitionGroup017_leaf07 partitionGroup017_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 17040) (left := 80) (right := 160)
    partitionGroup017_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 17120) (left := 80) (right := 80)
    partitionGroup017_leaf10 partitionGroup017_leaf11))))

end Elkies28.FinalProof
