import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup086_leaf00 : FlatLead.scan partitionIndexCheck 82560 80 = true := by
  decide +kernel

private theorem partitionGroup086_leaf01 : FlatLead.scan partitionIndexCheck 82640 80 = true := by
  decide +kernel

private theorem partitionGroup086_leaf02 : FlatLead.scan partitionIndexCheck 82720 80 = true := by
  decide +kernel

private theorem partitionGroup086_leaf03 : FlatLead.scan partitionIndexCheck 82800 80 = true := by
  decide +kernel

private theorem partitionGroup086_leaf04 : FlatLead.scan partitionIndexCheck 82880 80 = true := by
  decide +kernel

private theorem partitionGroup086_leaf05 : FlatLead.scan partitionIndexCheck 82960 80 = true := by
  decide +kernel

private theorem partitionGroup086_leaf06 : FlatLead.scan partitionIndexCheck 83040 80 = true := by
  decide +kernel

private theorem partitionGroup086_leaf07 : FlatLead.scan partitionIndexCheck 83120 80 = true := by
  decide +kernel

private theorem partitionGroup086_leaf08 : FlatLead.scan partitionIndexCheck 83200 80 = true := by
  decide +kernel

private theorem partitionGroup086_leaf09 : FlatLead.scan partitionIndexCheck 83280 80 = true := by
  decide +kernel

private theorem partitionGroup086_leaf10 : FlatLead.scan partitionIndexCheck 83360 80 = true := by
  decide +kernel

private theorem partitionGroup086_leaf11 : FlatLead.scan partitionIndexCheck 83440 80 = true := by
  decide +kernel

theorem partitionGroup086 : FlatLead.scan partitionIndexCheck 82560 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 82560) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 82560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 82560) (left := 80) (right := 160)
    partitionGroup086_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 82640) (left := 80) (right := 80)
    partitionGroup086_leaf01 partitionGroup086_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 82800) (left := 80) (right := 160)
    partitionGroup086_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 82880) (left := 80) (right := 80)
    partitionGroup086_leaf04 partitionGroup086_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 83040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 83040) (left := 80) (right := 160)
    partitionGroup086_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 83120) (left := 80) (right := 80)
    partitionGroup086_leaf07 partitionGroup086_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 83280) (left := 80) (right := 160)
    partitionGroup086_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 83360) (left := 80) (right := 80)
    partitionGroup086_leaf10 partitionGroup086_leaf11))))

end Elkies28.FinalProof
