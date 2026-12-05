import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup024_leaf00 : FlatLead.scan partitionIndexCheck 23040 80 = true := by
  decide +kernel

private theorem partitionGroup024_leaf01 : FlatLead.scan partitionIndexCheck 23120 80 = true := by
  decide +kernel

private theorem partitionGroup024_leaf02 : FlatLead.scan partitionIndexCheck 23200 80 = true := by
  decide +kernel

private theorem partitionGroup024_leaf03 : FlatLead.scan partitionIndexCheck 23280 80 = true := by
  decide +kernel

private theorem partitionGroup024_leaf04 : FlatLead.scan partitionIndexCheck 23360 80 = true := by
  decide +kernel

private theorem partitionGroup024_leaf05 : FlatLead.scan partitionIndexCheck 23440 80 = true := by
  decide +kernel

private theorem partitionGroup024_leaf06 : FlatLead.scan partitionIndexCheck 23520 80 = true := by
  decide +kernel

private theorem partitionGroup024_leaf07 : FlatLead.scan partitionIndexCheck 23600 80 = true := by
  decide +kernel

private theorem partitionGroup024_leaf08 : FlatLead.scan partitionIndexCheck 23680 80 = true := by
  decide +kernel

private theorem partitionGroup024_leaf09 : FlatLead.scan partitionIndexCheck 23760 80 = true := by
  decide +kernel

private theorem partitionGroup024_leaf10 : FlatLead.scan partitionIndexCheck 23840 80 = true := by
  decide +kernel

private theorem partitionGroup024_leaf11 : FlatLead.scan partitionIndexCheck 23920 80 = true := by
  decide +kernel

theorem partitionGroup024 : FlatLead.scan partitionIndexCheck 23040 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 23040) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 23040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 23040) (left := 80) (right := 160)
    partitionGroup024_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 23120) (left := 80) (right := 80)
    partitionGroup024_leaf01 partitionGroup024_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 23280) (left := 80) (right := 160)
    partitionGroup024_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 23360) (left := 80) (right := 80)
    partitionGroup024_leaf04 partitionGroup024_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 23520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 23520) (left := 80) (right := 160)
    partitionGroup024_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 23600) (left := 80) (right := 80)
    partitionGroup024_leaf07 partitionGroup024_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 23760) (left := 80) (right := 160)
    partitionGroup024_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 23840) (left := 80) (right := 80)
    partitionGroup024_leaf10 partitionGroup024_leaf11))))

end Elkies28.FinalProof
