import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup005_leaf00 : FlatLead.scan partitionIndexCheck 4800 80 = true := by
  decide +kernel

private theorem partitionGroup005_leaf01 : FlatLead.scan partitionIndexCheck 4880 80 = true := by
  decide +kernel

private theorem partitionGroup005_leaf02 : FlatLead.scan partitionIndexCheck 4960 80 = true := by
  decide +kernel

private theorem partitionGroup005_leaf03 : FlatLead.scan partitionIndexCheck 5040 80 = true := by
  decide +kernel

private theorem partitionGroup005_leaf04 : FlatLead.scan partitionIndexCheck 5120 80 = true := by
  decide +kernel

private theorem partitionGroup005_leaf05 : FlatLead.scan partitionIndexCheck 5200 80 = true := by
  decide +kernel

private theorem partitionGroup005_leaf06 : FlatLead.scan partitionIndexCheck 5280 80 = true := by
  decide +kernel

private theorem partitionGroup005_leaf07 : FlatLead.scan partitionIndexCheck 5360 80 = true := by
  decide +kernel

private theorem partitionGroup005_leaf08 : FlatLead.scan partitionIndexCheck 5440 80 = true := by
  decide +kernel

private theorem partitionGroup005_leaf09 : FlatLead.scan partitionIndexCheck 5520 80 = true := by
  decide +kernel

private theorem partitionGroup005_leaf10 : FlatLead.scan partitionIndexCheck 5600 80 = true := by
  decide +kernel

private theorem partitionGroup005_leaf11 : FlatLead.scan partitionIndexCheck 5680 80 = true := by
  decide +kernel

theorem partitionGroup005 : FlatLead.scan partitionIndexCheck 4800 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 4800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 4800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 4800) (left := 80) (right := 160)
    partitionGroup005_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 4880) (left := 80) (right := 80)
    partitionGroup005_leaf01 partitionGroup005_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 5040) (left := 80) (right := 160)
    partitionGroup005_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 5120) (left := 80) (right := 80)
    partitionGroup005_leaf04 partitionGroup005_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 5280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 5280) (left := 80) (right := 160)
    partitionGroup005_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 5360) (left := 80) (right := 80)
    partitionGroup005_leaf07 partitionGroup005_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 5520) (left := 80) (right := 160)
    partitionGroup005_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 5600) (left := 80) (right := 80)
    partitionGroup005_leaf10 partitionGroup005_leaf11))))

end Elkies28.FinalProof
