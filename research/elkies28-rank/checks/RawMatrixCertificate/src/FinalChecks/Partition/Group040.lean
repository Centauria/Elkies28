import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup040_leaf00 : FlatLead.scan partitionIndexCheck 38400 80 = true := by
  decide +kernel

private theorem partitionGroup040_leaf01 : FlatLead.scan partitionIndexCheck 38480 80 = true := by
  decide +kernel

private theorem partitionGroup040_leaf02 : FlatLead.scan partitionIndexCheck 38560 80 = true := by
  decide +kernel

private theorem partitionGroup040_leaf03 : FlatLead.scan partitionIndexCheck 38640 80 = true := by
  decide +kernel

private theorem partitionGroup040_leaf04 : FlatLead.scan partitionIndexCheck 38720 80 = true := by
  decide +kernel

private theorem partitionGroup040_leaf05 : FlatLead.scan partitionIndexCheck 38800 80 = true := by
  decide +kernel

private theorem partitionGroup040_leaf06 : FlatLead.scan partitionIndexCheck 38880 80 = true := by
  decide +kernel

private theorem partitionGroup040_leaf07 : FlatLead.scan partitionIndexCheck 38960 80 = true := by
  decide +kernel

private theorem partitionGroup040_leaf08 : FlatLead.scan partitionIndexCheck 39040 80 = true := by
  decide +kernel

private theorem partitionGroup040_leaf09 : FlatLead.scan partitionIndexCheck 39120 80 = true := by
  decide +kernel

private theorem partitionGroup040_leaf10 : FlatLead.scan partitionIndexCheck 39200 80 = true := by
  decide +kernel

private theorem partitionGroup040_leaf11 : FlatLead.scan partitionIndexCheck 39280 80 = true := by
  decide +kernel

theorem partitionGroup040 : FlatLead.scan partitionIndexCheck 38400 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 38400) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 38400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 38400) (left := 80) (right := 160)
    partitionGroup040_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 38480) (left := 80) (right := 80)
    partitionGroup040_leaf01 partitionGroup040_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 38640) (left := 80) (right := 160)
    partitionGroup040_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 38720) (left := 80) (right := 80)
    partitionGroup040_leaf04 partitionGroup040_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 38880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 38880) (left := 80) (right := 160)
    partitionGroup040_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 38960) (left := 80) (right := 80)
    partitionGroup040_leaf07 partitionGroup040_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 39120) (left := 80) (right := 160)
    partitionGroup040_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 39200) (left := 80) (right := 80)
    partitionGroup040_leaf10 partitionGroup040_leaf11))))

end Elkies28.FinalProof
