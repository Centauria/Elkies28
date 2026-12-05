import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup015_leaf00 : FlatLead.scan partitionIndexCheck 14400 80 = true := by
  decide +kernel

private theorem partitionGroup015_leaf01 : FlatLead.scan partitionIndexCheck 14480 80 = true := by
  decide +kernel

private theorem partitionGroup015_leaf02 : FlatLead.scan partitionIndexCheck 14560 80 = true := by
  decide +kernel

private theorem partitionGroup015_leaf03 : FlatLead.scan partitionIndexCheck 14640 80 = true := by
  decide +kernel

private theorem partitionGroup015_leaf04 : FlatLead.scan partitionIndexCheck 14720 80 = true := by
  decide +kernel

private theorem partitionGroup015_leaf05 : FlatLead.scan partitionIndexCheck 14800 80 = true := by
  decide +kernel

private theorem partitionGroup015_leaf06 : FlatLead.scan partitionIndexCheck 14880 80 = true := by
  decide +kernel

private theorem partitionGroup015_leaf07 : FlatLead.scan partitionIndexCheck 14960 80 = true := by
  decide +kernel

private theorem partitionGroup015_leaf08 : FlatLead.scan partitionIndexCheck 15040 80 = true := by
  decide +kernel

private theorem partitionGroup015_leaf09 : FlatLead.scan partitionIndexCheck 15120 80 = true := by
  decide +kernel

private theorem partitionGroup015_leaf10 : FlatLead.scan partitionIndexCheck 15200 80 = true := by
  decide +kernel

private theorem partitionGroup015_leaf11 : FlatLead.scan partitionIndexCheck 15280 80 = true := by
  decide +kernel

theorem partitionGroup015 : FlatLead.scan partitionIndexCheck 14400 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 14400) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 14400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 14400) (left := 80) (right := 160)
    partitionGroup015_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 14480) (left := 80) (right := 80)
    partitionGroup015_leaf01 partitionGroup015_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 14640) (left := 80) (right := 160)
    partitionGroup015_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 14720) (left := 80) (right := 80)
    partitionGroup015_leaf04 partitionGroup015_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 14880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 14880) (left := 80) (right := 160)
    partitionGroup015_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 14960) (left := 80) (right := 80)
    partitionGroup015_leaf07 partitionGroup015_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 15120) (left := 80) (right := 160)
    partitionGroup015_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 15200) (left := 80) (right := 80)
    partitionGroup015_leaf10 partitionGroup015_leaf11))))

end Elkies28.FinalProof
