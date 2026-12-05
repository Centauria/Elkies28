import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup067_leaf00 : FlatLead.scan pivotCheck 64320 80 = true := by
  decide +kernel

private theorem pivotGroup067_leaf01 : FlatLead.scan pivotCheck 64400 80 = true := by
  decide +kernel

private theorem pivotGroup067_leaf02 : FlatLead.scan pivotCheck 64480 80 = true := by
  decide +kernel

private theorem pivotGroup067_leaf03 : FlatLead.scan pivotCheck 64560 80 = true := by
  decide +kernel

private theorem pivotGroup067_leaf04 : FlatLead.scan pivotCheck 64640 80 = true := by
  decide +kernel

private theorem pivotGroup067_leaf05 : FlatLead.scan pivotCheck 64720 80 = true := by
  decide +kernel

private theorem pivotGroup067_leaf06 : FlatLead.scan pivotCheck 64800 80 = true := by
  decide +kernel

private theorem pivotGroup067_leaf07 : FlatLead.scan pivotCheck 64880 80 = true := by
  decide +kernel

private theorem pivotGroup067_leaf08 : FlatLead.scan pivotCheck 64960 80 = true := by
  decide +kernel

private theorem pivotGroup067_leaf09 : FlatLead.scan pivotCheck 65040 80 = true := by
  decide +kernel

private theorem pivotGroup067_leaf10 : FlatLead.scan pivotCheck 65120 80 = true := by
  decide +kernel

private theorem pivotGroup067_leaf11 : FlatLead.scan pivotCheck 65200 80 = true := by
  decide +kernel

theorem pivotGroup067 : FlatLead.scan pivotCheck 64320 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 64320) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 64320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 64320) (left := 80) (right := 160)
    pivotGroup067_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 64400) (left := 80) (right := 80)
    pivotGroup067_leaf01 pivotGroup067_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 64560) (left := 80) (right := 160)
    pivotGroup067_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 64640) (left := 80) (right := 80)
    pivotGroup067_leaf04 pivotGroup067_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 64800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 64800) (left := 80) (right := 160)
    pivotGroup067_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 64880) (left := 80) (right := 80)
    pivotGroup067_leaf07 pivotGroup067_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 65040) (left := 80) (right := 160)
    pivotGroup067_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 65120) (left := 80) (right := 80)
    pivotGroup067_leaf10 pivotGroup067_leaf11))))

end Elkies28.FinalProof
