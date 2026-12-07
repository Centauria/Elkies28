import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup050_leaf00 : FlatLead.scan pivotCheck 48000 80 = true := by
  decide +kernel

private theorem pivotGroup050_leaf01 : FlatLead.scan pivotCheck 48080 80 = true := by
  decide +kernel

private theorem pivotGroup050_leaf02 : FlatLead.scan pivotCheck 48160 80 = true := by
  decide +kernel

private theorem pivotGroup050_leaf03 : FlatLead.scan pivotCheck 48240 80 = true := by
  decide +kernel

private theorem pivotGroup050_leaf04 : FlatLead.scan pivotCheck 48320 80 = true := by
  decide +kernel

private theorem pivotGroup050_leaf05 : FlatLead.scan pivotCheck 48400 80 = true := by
  decide +kernel

private theorem pivotGroup050_leaf06 : FlatLead.scan pivotCheck 48480 80 = true := by
  decide +kernel

private theorem pivotGroup050_leaf07 : FlatLead.scan pivotCheck 48560 80 = true := by
  decide +kernel

private theorem pivotGroup050_leaf08 : FlatLead.scan pivotCheck 48640 80 = true := by
  decide +kernel

private theorem pivotGroup050_leaf09 : FlatLead.scan pivotCheck 48720 80 = true := by
  decide +kernel

private theorem pivotGroup050_leaf10 : FlatLead.scan pivotCheck 48800 80 = true := by
  decide +kernel

private theorem pivotGroup050_leaf11 : FlatLead.scan pivotCheck 48880 80 = true := by
  decide +kernel

theorem pivotGroup050 : FlatLead.scan pivotCheck 48000 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 48000) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 48000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 48000) (left := 80) (right := 160)
    pivotGroup050_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 48080) (left := 80) (right := 80)
    pivotGroup050_leaf01 pivotGroup050_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 48240) (left := 80) (right := 160)
    pivotGroup050_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 48320) (left := 80) (right := 80)
    pivotGroup050_leaf04 pivotGroup050_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 48480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 48480) (left := 80) (right := 160)
    pivotGroup050_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 48560) (left := 80) (right := 80)
    pivotGroup050_leaf07 pivotGroup050_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 48720) (left := 80) (right := 160)
    pivotGroup050_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 48800) (left := 80) (right := 80)
    pivotGroup050_leaf10 pivotGroup050_leaf11))))

end Elkies28.FinalProof
