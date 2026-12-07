import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup068_leaf00 : FlatLead.scan partitionIndexCheck 65280 80 = true := by
  decide +kernel

private theorem partitionGroup068_leaf01 : FlatLead.scan partitionIndexCheck 65360 80 = true := by
  decide +kernel

private theorem partitionGroup068_leaf02 : FlatLead.scan partitionIndexCheck 65440 80 = true := by
  decide +kernel

private theorem partitionGroup068_leaf03 : FlatLead.scan partitionIndexCheck 65520 80 = true := by
  decide +kernel

private theorem partitionGroup068_leaf04 : FlatLead.scan partitionIndexCheck 65600 80 = true := by
  decide +kernel

private theorem partitionGroup068_leaf05 : FlatLead.scan partitionIndexCheck 65680 80 = true := by
  decide +kernel

private theorem partitionGroup068_leaf06 : FlatLead.scan partitionIndexCheck 65760 80 = true := by
  decide +kernel

private theorem partitionGroup068_leaf07 : FlatLead.scan partitionIndexCheck 65840 80 = true := by
  decide +kernel

private theorem partitionGroup068_leaf08 : FlatLead.scan partitionIndexCheck 65920 80 = true := by
  decide +kernel

private theorem partitionGroup068_leaf09 : FlatLead.scan partitionIndexCheck 66000 80 = true := by
  decide +kernel

private theorem partitionGroup068_leaf10 : FlatLead.scan partitionIndexCheck 66080 80 = true := by
  decide +kernel

private theorem partitionGroup068_leaf11 : FlatLead.scan partitionIndexCheck 66160 80 = true := by
  decide +kernel

theorem partitionGroup068 : FlatLead.scan partitionIndexCheck 65280 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 65280) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 65280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 65280) (left := 80) (right := 160)
    partitionGroup068_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 65360) (left := 80) (right := 80)
    partitionGroup068_leaf01 partitionGroup068_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 65520) (left := 80) (right := 160)
    partitionGroup068_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 65600) (left := 80) (right := 80)
    partitionGroup068_leaf04 partitionGroup068_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 65760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 65760) (left := 80) (right := 160)
    partitionGroup068_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 65840) (left := 80) (right := 80)
    partitionGroup068_leaf07 partitionGroup068_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 66000) (left := 80) (right := 160)
    partitionGroup068_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 66080) (left := 80) (right := 80)
    partitionGroup068_leaf10 partitionGroup068_leaf11))))

end Elkies28.FinalProof
