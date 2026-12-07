import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup042_leaf00 : FlatLead.scan partitionIndexCheck 40320 80 = true := by
  decide +kernel

private theorem partitionGroup042_leaf01 : FlatLead.scan partitionIndexCheck 40400 80 = true := by
  decide +kernel

private theorem partitionGroup042_leaf02 : FlatLead.scan partitionIndexCheck 40480 80 = true := by
  decide +kernel

private theorem partitionGroup042_leaf03 : FlatLead.scan partitionIndexCheck 40560 80 = true := by
  decide +kernel

private theorem partitionGroup042_leaf04 : FlatLead.scan partitionIndexCheck 40640 80 = true := by
  decide +kernel

private theorem partitionGroup042_leaf05 : FlatLead.scan partitionIndexCheck 40720 80 = true := by
  decide +kernel

private theorem partitionGroup042_leaf06 : FlatLead.scan partitionIndexCheck 40800 80 = true := by
  decide +kernel

private theorem partitionGroup042_leaf07 : FlatLead.scan partitionIndexCheck 40880 80 = true := by
  decide +kernel

private theorem partitionGroup042_leaf08 : FlatLead.scan partitionIndexCheck 40960 80 = true := by
  decide +kernel

private theorem partitionGroup042_leaf09 : FlatLead.scan partitionIndexCheck 41040 80 = true := by
  decide +kernel

private theorem partitionGroup042_leaf10 : FlatLead.scan partitionIndexCheck 41120 80 = true := by
  decide +kernel

private theorem partitionGroup042_leaf11 : FlatLead.scan partitionIndexCheck 41200 80 = true := by
  decide +kernel

theorem partitionGroup042 : FlatLead.scan partitionIndexCheck 40320 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 40320) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 40320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 40320) (left := 80) (right := 160)
    partitionGroup042_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 40400) (left := 80) (right := 80)
    partitionGroup042_leaf01 partitionGroup042_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 40560) (left := 80) (right := 160)
    partitionGroup042_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 40640) (left := 80) (right := 80)
    partitionGroup042_leaf04 partitionGroup042_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 40800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 40800) (left := 80) (right := 160)
    partitionGroup042_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 40880) (left := 80) (right := 80)
    partitionGroup042_leaf07 partitionGroup042_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 41040) (left := 80) (right := 160)
    partitionGroup042_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 41120) (left := 80) (right := 80)
    partitionGroup042_leaf10 partitionGroup042_leaf11))))

end Elkies28.FinalProof
