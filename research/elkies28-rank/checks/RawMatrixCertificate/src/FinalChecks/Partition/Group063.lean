import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup063_leaf00 : FlatLead.scan partitionIndexCheck 60480 80 = true := by
  decide +kernel

private theorem partitionGroup063_leaf01 : FlatLead.scan partitionIndexCheck 60560 80 = true := by
  decide +kernel

private theorem partitionGroup063_leaf02 : FlatLead.scan partitionIndexCheck 60640 80 = true := by
  decide +kernel

private theorem partitionGroup063_leaf03 : FlatLead.scan partitionIndexCheck 60720 80 = true := by
  decide +kernel

private theorem partitionGroup063_leaf04 : FlatLead.scan partitionIndexCheck 60800 80 = true := by
  decide +kernel

private theorem partitionGroup063_leaf05 : FlatLead.scan partitionIndexCheck 60880 80 = true := by
  decide +kernel

private theorem partitionGroup063_leaf06 : FlatLead.scan partitionIndexCheck 60960 80 = true := by
  decide +kernel

private theorem partitionGroup063_leaf07 : FlatLead.scan partitionIndexCheck 61040 80 = true := by
  decide +kernel

private theorem partitionGroup063_leaf08 : FlatLead.scan partitionIndexCheck 61120 80 = true := by
  decide +kernel

private theorem partitionGroup063_leaf09 : FlatLead.scan partitionIndexCheck 61200 80 = true := by
  decide +kernel

private theorem partitionGroup063_leaf10 : FlatLead.scan partitionIndexCheck 61280 80 = true := by
  decide +kernel

private theorem partitionGroup063_leaf11 : FlatLead.scan partitionIndexCheck 61360 80 = true := by
  decide +kernel

theorem partitionGroup063 : FlatLead.scan partitionIndexCheck 60480 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 60480) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 60480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 60480) (left := 80) (right := 160)
    partitionGroup063_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 60560) (left := 80) (right := 80)
    partitionGroup063_leaf01 partitionGroup063_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 60720) (left := 80) (right := 160)
    partitionGroup063_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 60800) (left := 80) (right := 80)
    partitionGroup063_leaf04 partitionGroup063_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 60960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 60960) (left := 80) (right := 160)
    partitionGroup063_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 61040) (left := 80) (right := 80)
    partitionGroup063_leaf07 partitionGroup063_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 61200) (left := 80) (right := 160)
    partitionGroup063_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 61280) (left := 80) (right := 80)
    partitionGroup063_leaf10 partitionGroup063_leaf11))))

end Elkies28.FinalProof
