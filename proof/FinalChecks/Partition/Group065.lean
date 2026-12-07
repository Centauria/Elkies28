import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup065_leaf00 : FlatLead.scan partitionIndexCheck 62400 80 = true := by
  decide +kernel

private theorem partitionGroup065_leaf01 : FlatLead.scan partitionIndexCheck 62480 80 = true := by
  decide +kernel

private theorem partitionGroup065_leaf02 : FlatLead.scan partitionIndexCheck 62560 80 = true := by
  decide +kernel

private theorem partitionGroup065_leaf03 : FlatLead.scan partitionIndexCheck 62640 80 = true := by
  decide +kernel

private theorem partitionGroup065_leaf04 : FlatLead.scan partitionIndexCheck 62720 80 = true := by
  decide +kernel

private theorem partitionGroup065_leaf05 : FlatLead.scan partitionIndexCheck 62800 80 = true := by
  decide +kernel

private theorem partitionGroup065_leaf06 : FlatLead.scan partitionIndexCheck 62880 80 = true := by
  decide +kernel

private theorem partitionGroup065_leaf07 : FlatLead.scan partitionIndexCheck 62960 80 = true := by
  decide +kernel

private theorem partitionGroup065_leaf08 : FlatLead.scan partitionIndexCheck 63040 80 = true := by
  decide +kernel

private theorem partitionGroup065_leaf09 : FlatLead.scan partitionIndexCheck 63120 80 = true := by
  decide +kernel

private theorem partitionGroup065_leaf10 : FlatLead.scan partitionIndexCheck 63200 80 = true := by
  decide +kernel

private theorem partitionGroup065_leaf11 : FlatLead.scan partitionIndexCheck 63280 80 = true := by
  decide +kernel

theorem partitionGroup065 : FlatLead.scan partitionIndexCheck 62400 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 62400) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 62400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 62400) (left := 80) (right := 160)
    partitionGroup065_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 62480) (left := 80) (right := 80)
    partitionGroup065_leaf01 partitionGroup065_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 62640) (left := 80) (right := 160)
    partitionGroup065_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 62720) (left := 80) (right := 80)
    partitionGroup065_leaf04 partitionGroup065_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 62880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 62880) (left := 80) (right := 160)
    partitionGroup065_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 62960) (left := 80) (right := 80)
    partitionGroup065_leaf07 partitionGroup065_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 63120) (left := 80) (right := 160)
    partitionGroup065_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 63200) (left := 80) (right := 80)
    partitionGroup065_leaf10 partitionGroup065_leaf11))))

end Elkies28.FinalProof
