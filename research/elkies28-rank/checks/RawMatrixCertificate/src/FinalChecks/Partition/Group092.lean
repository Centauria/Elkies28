import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup092_leaf00 : FlatLead.scan partitionIndexCheck 88320 80 = true := by
  decide +kernel

private theorem partitionGroup092_leaf01 : FlatLead.scan partitionIndexCheck 88400 80 = true := by
  decide +kernel

private theorem partitionGroup092_leaf02 : FlatLead.scan partitionIndexCheck 88480 80 = true := by
  decide +kernel

private theorem partitionGroup092_leaf03 : FlatLead.scan partitionIndexCheck 88560 80 = true := by
  decide +kernel

private theorem partitionGroup092_leaf04 : FlatLead.scan partitionIndexCheck 88640 80 = true := by
  decide +kernel

private theorem partitionGroup092_leaf05 : FlatLead.scan partitionIndexCheck 88720 80 = true := by
  decide +kernel

private theorem partitionGroup092_leaf06 : FlatLead.scan partitionIndexCheck 88800 80 = true := by
  decide +kernel

private theorem partitionGroup092_leaf07 : FlatLead.scan partitionIndexCheck 88880 80 = true := by
  decide +kernel

private theorem partitionGroup092_leaf08 : FlatLead.scan partitionIndexCheck 88960 80 = true := by
  decide +kernel

private theorem partitionGroup092_leaf09 : FlatLead.scan partitionIndexCheck 89040 80 = true := by
  decide +kernel

private theorem partitionGroup092_leaf10 : FlatLead.scan partitionIndexCheck 89120 80 = true := by
  decide +kernel

private theorem partitionGroup092_leaf11 : FlatLead.scan partitionIndexCheck 89200 80 = true := by
  decide +kernel

theorem partitionGroup092 : FlatLead.scan partitionIndexCheck 88320 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 88320) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 88320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 88320) (left := 80) (right := 160)
    partitionGroup092_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 88400) (left := 80) (right := 80)
    partitionGroup092_leaf01 partitionGroup092_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 88560) (left := 80) (right := 160)
    partitionGroup092_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 88640) (left := 80) (right := 80)
    partitionGroup092_leaf04 partitionGroup092_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 88800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 88800) (left := 80) (right := 160)
    partitionGroup092_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 88880) (left := 80) (right := 80)
    partitionGroup092_leaf07 partitionGroup092_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 89040) (left := 80) (right := 160)
    partitionGroup092_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 89120) (left := 80) (right := 80)
    partitionGroup092_leaf10 partitionGroup092_leaf11))))

end Elkies28.FinalProof
