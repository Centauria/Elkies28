import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup053_leaf00 : FlatLead.scan partitionIndexCheck 50880 80 = true := by
  decide +kernel

private theorem partitionGroup053_leaf01 : FlatLead.scan partitionIndexCheck 50960 80 = true := by
  decide +kernel

private theorem partitionGroup053_leaf02 : FlatLead.scan partitionIndexCheck 51040 80 = true := by
  decide +kernel

private theorem partitionGroup053_leaf03 : FlatLead.scan partitionIndexCheck 51120 80 = true := by
  decide +kernel

private theorem partitionGroup053_leaf04 : FlatLead.scan partitionIndexCheck 51200 80 = true := by
  decide +kernel

private theorem partitionGroup053_leaf05 : FlatLead.scan partitionIndexCheck 51280 80 = true := by
  decide +kernel

private theorem partitionGroup053_leaf06 : FlatLead.scan partitionIndexCheck 51360 80 = true := by
  decide +kernel

private theorem partitionGroup053_leaf07 : FlatLead.scan partitionIndexCheck 51440 80 = true := by
  decide +kernel

private theorem partitionGroup053_leaf08 : FlatLead.scan partitionIndexCheck 51520 80 = true := by
  decide +kernel

private theorem partitionGroup053_leaf09 : FlatLead.scan partitionIndexCheck 51600 80 = true := by
  decide +kernel

private theorem partitionGroup053_leaf10 : FlatLead.scan partitionIndexCheck 51680 80 = true := by
  decide +kernel

private theorem partitionGroup053_leaf11 : FlatLead.scan partitionIndexCheck 51760 80 = true := by
  decide +kernel

theorem partitionGroup053 : FlatLead.scan partitionIndexCheck 50880 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 50880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 50880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 50880) (left := 80) (right := 160)
    partitionGroup053_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 50960) (left := 80) (right := 80)
    partitionGroup053_leaf01 partitionGroup053_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 51120) (left := 80) (right := 160)
    partitionGroup053_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 51200) (left := 80) (right := 80)
    partitionGroup053_leaf04 partitionGroup053_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 51360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 51360) (left := 80) (right := 160)
    partitionGroup053_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 51440) (left := 80) (right := 80)
    partitionGroup053_leaf07 partitionGroup053_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 51600) (left := 80) (right := 160)
    partitionGroup053_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 51680) (left := 80) (right := 80)
    partitionGroup053_leaf10 partitionGroup053_leaf11))))

end Elkies28.FinalProof
