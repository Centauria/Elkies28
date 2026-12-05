import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup050_leaf00 : FlatLead.scan partitionIndexCheck 48000 80 = true := by
  decide +kernel

private theorem partitionGroup050_leaf01 : FlatLead.scan partitionIndexCheck 48080 80 = true := by
  decide +kernel

private theorem partitionGroup050_leaf02 : FlatLead.scan partitionIndexCheck 48160 80 = true := by
  decide +kernel

private theorem partitionGroup050_leaf03 : FlatLead.scan partitionIndexCheck 48240 80 = true := by
  decide +kernel

private theorem partitionGroup050_leaf04 : FlatLead.scan partitionIndexCheck 48320 80 = true := by
  decide +kernel

private theorem partitionGroup050_leaf05 : FlatLead.scan partitionIndexCheck 48400 80 = true := by
  decide +kernel

private theorem partitionGroup050_leaf06 : FlatLead.scan partitionIndexCheck 48480 80 = true := by
  decide +kernel

private theorem partitionGroup050_leaf07 : FlatLead.scan partitionIndexCheck 48560 80 = true := by
  decide +kernel

private theorem partitionGroup050_leaf08 : FlatLead.scan partitionIndexCheck 48640 80 = true := by
  decide +kernel

private theorem partitionGroup050_leaf09 : FlatLead.scan partitionIndexCheck 48720 80 = true := by
  decide +kernel

private theorem partitionGroup050_leaf10 : FlatLead.scan partitionIndexCheck 48800 80 = true := by
  decide +kernel

private theorem partitionGroup050_leaf11 : FlatLead.scan partitionIndexCheck 48880 80 = true := by
  decide +kernel

theorem partitionGroup050 : FlatLead.scan partitionIndexCheck 48000 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 48000) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 48000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 48000) (left := 80) (right := 160)
    partitionGroup050_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 48080) (left := 80) (right := 80)
    partitionGroup050_leaf01 partitionGroup050_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 48240) (left := 80) (right := 160)
    partitionGroup050_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 48320) (left := 80) (right := 80)
    partitionGroup050_leaf04 partitionGroup050_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 48480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 48480) (left := 80) (right := 160)
    partitionGroup050_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 48560) (left := 80) (right := 80)
    partitionGroup050_leaf07 partitionGroup050_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 48720) (left := 80) (right := 160)
    partitionGroup050_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 48800) (left := 80) (right := 80)
    partitionGroup050_leaf10 partitionGroup050_leaf11))))

end Elkies28.FinalProof
