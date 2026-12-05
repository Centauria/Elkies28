import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup067_leaf00 : FlatLead.scan partitionIndexCheck 64320 80 = true := by
  decide +kernel

private theorem partitionGroup067_leaf01 : FlatLead.scan partitionIndexCheck 64400 80 = true := by
  decide +kernel

private theorem partitionGroup067_leaf02 : FlatLead.scan partitionIndexCheck 64480 80 = true := by
  decide +kernel

private theorem partitionGroup067_leaf03 : FlatLead.scan partitionIndexCheck 64560 80 = true := by
  decide +kernel

private theorem partitionGroup067_leaf04 : FlatLead.scan partitionIndexCheck 64640 80 = true := by
  decide +kernel

private theorem partitionGroup067_leaf05 : FlatLead.scan partitionIndexCheck 64720 80 = true := by
  decide +kernel

private theorem partitionGroup067_leaf06 : FlatLead.scan partitionIndexCheck 64800 80 = true := by
  decide +kernel

private theorem partitionGroup067_leaf07 : FlatLead.scan partitionIndexCheck 64880 80 = true := by
  decide +kernel

private theorem partitionGroup067_leaf08 : FlatLead.scan partitionIndexCheck 64960 80 = true := by
  decide +kernel

private theorem partitionGroup067_leaf09 : FlatLead.scan partitionIndexCheck 65040 80 = true := by
  decide +kernel

private theorem partitionGroup067_leaf10 : FlatLead.scan partitionIndexCheck 65120 80 = true := by
  decide +kernel

private theorem partitionGroup067_leaf11 : FlatLead.scan partitionIndexCheck 65200 80 = true := by
  decide +kernel

theorem partitionGroup067 : FlatLead.scan partitionIndexCheck 64320 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 64320) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 64320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 64320) (left := 80) (right := 160)
    partitionGroup067_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 64400) (left := 80) (right := 80)
    partitionGroup067_leaf01 partitionGroup067_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 64560) (left := 80) (right := 160)
    partitionGroup067_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 64640) (left := 80) (right := 80)
    partitionGroup067_leaf04 partitionGroup067_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 64800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 64800) (left := 80) (right := 160)
    partitionGroup067_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 64880) (left := 80) (right := 80)
    partitionGroup067_leaf07 partitionGroup067_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 65040) (left := 80) (right := 160)
    partitionGroup067_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 65120) (left := 80) (right := 80)
    partitionGroup067_leaf10 partitionGroup067_leaf11))))

end Elkies28.FinalProof
