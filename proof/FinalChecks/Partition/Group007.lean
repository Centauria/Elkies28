import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup007_leaf00 : FlatLead.scan partitionIndexCheck 6720 80 = true := by
  decide +kernel

private theorem partitionGroup007_leaf01 : FlatLead.scan partitionIndexCheck 6800 80 = true := by
  decide +kernel

private theorem partitionGroup007_leaf02 : FlatLead.scan partitionIndexCheck 6880 80 = true := by
  decide +kernel

private theorem partitionGroup007_leaf03 : FlatLead.scan partitionIndexCheck 6960 80 = true := by
  decide +kernel

private theorem partitionGroup007_leaf04 : FlatLead.scan partitionIndexCheck 7040 80 = true := by
  decide +kernel

private theorem partitionGroup007_leaf05 : FlatLead.scan partitionIndexCheck 7120 80 = true := by
  decide +kernel

private theorem partitionGroup007_leaf06 : FlatLead.scan partitionIndexCheck 7200 80 = true := by
  decide +kernel

private theorem partitionGroup007_leaf07 : FlatLead.scan partitionIndexCheck 7280 80 = true := by
  decide +kernel

private theorem partitionGroup007_leaf08 : FlatLead.scan partitionIndexCheck 7360 80 = true := by
  decide +kernel

private theorem partitionGroup007_leaf09 : FlatLead.scan partitionIndexCheck 7440 80 = true := by
  decide +kernel

private theorem partitionGroup007_leaf10 : FlatLead.scan partitionIndexCheck 7520 80 = true := by
  decide +kernel

private theorem partitionGroup007_leaf11 : FlatLead.scan partitionIndexCheck 7600 80 = true := by
  decide +kernel

theorem partitionGroup007 : FlatLead.scan partitionIndexCheck 6720 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 6720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 6720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 6720) (left := 80) (right := 160)
    partitionGroup007_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 6800) (left := 80) (right := 80)
    partitionGroup007_leaf01 partitionGroup007_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 6960) (left := 80) (right := 160)
    partitionGroup007_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 7040) (left := 80) (right := 80)
    partitionGroup007_leaf04 partitionGroup007_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 7200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 7200) (left := 80) (right := 160)
    partitionGroup007_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 7280) (left := 80) (right := 80)
    partitionGroup007_leaf07 partitionGroup007_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 7440) (left := 80) (right := 160)
    partitionGroup007_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 7520) (left := 80) (right := 80)
    partitionGroup007_leaf10 partitionGroup007_leaf11))))

end Elkies28.FinalProof
