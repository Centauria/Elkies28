import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup038_leaf00 : FlatLead.scan partitionIndexCheck 36480 80 = true := by
  decide +kernel

private theorem partitionGroup038_leaf01 : FlatLead.scan partitionIndexCheck 36560 80 = true := by
  decide +kernel

private theorem partitionGroup038_leaf02 : FlatLead.scan partitionIndexCheck 36640 80 = true := by
  decide +kernel

private theorem partitionGroup038_leaf03 : FlatLead.scan partitionIndexCheck 36720 80 = true := by
  decide +kernel

private theorem partitionGroup038_leaf04 : FlatLead.scan partitionIndexCheck 36800 80 = true := by
  decide +kernel

private theorem partitionGroup038_leaf05 : FlatLead.scan partitionIndexCheck 36880 80 = true := by
  decide +kernel

private theorem partitionGroup038_leaf06 : FlatLead.scan partitionIndexCheck 36960 80 = true := by
  decide +kernel

private theorem partitionGroup038_leaf07 : FlatLead.scan partitionIndexCheck 37040 80 = true := by
  decide +kernel

private theorem partitionGroup038_leaf08 : FlatLead.scan partitionIndexCheck 37120 80 = true := by
  decide +kernel

private theorem partitionGroup038_leaf09 : FlatLead.scan partitionIndexCheck 37200 80 = true := by
  decide +kernel

private theorem partitionGroup038_leaf10 : FlatLead.scan partitionIndexCheck 37280 80 = true := by
  decide +kernel

private theorem partitionGroup038_leaf11 : FlatLead.scan partitionIndexCheck 37360 80 = true := by
  decide +kernel

theorem partitionGroup038 : FlatLead.scan partitionIndexCheck 36480 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 36480) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 36480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 36480) (left := 80) (right := 160)
    partitionGroup038_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 36560) (left := 80) (right := 80)
    partitionGroup038_leaf01 partitionGroup038_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 36720) (left := 80) (right := 160)
    partitionGroup038_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 36800) (left := 80) (right := 80)
    partitionGroup038_leaf04 partitionGroup038_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 36960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 36960) (left := 80) (right := 160)
    partitionGroup038_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 37040) (left := 80) (right := 80)
    partitionGroup038_leaf07 partitionGroup038_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 37200) (left := 80) (right := 160)
    partitionGroup038_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 37280) (left := 80) (right := 80)
    partitionGroup038_leaf10 partitionGroup038_leaf11))))

end Elkies28.FinalProof
