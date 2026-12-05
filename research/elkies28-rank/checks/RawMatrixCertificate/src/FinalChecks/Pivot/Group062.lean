import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup062_leaf00 : FlatLead.scan pivotCheck 59520 80 = true := by
  decide +kernel

private theorem pivotGroup062_leaf01 : FlatLead.scan pivotCheck 59600 80 = true := by
  decide +kernel

private theorem pivotGroup062_leaf02 : FlatLead.scan pivotCheck 59680 80 = true := by
  decide +kernel

private theorem pivotGroup062_leaf03 : FlatLead.scan pivotCheck 59760 80 = true := by
  decide +kernel

private theorem pivotGroup062_leaf04 : FlatLead.scan pivotCheck 59840 80 = true := by
  decide +kernel

private theorem pivotGroup062_leaf05 : FlatLead.scan pivotCheck 59920 80 = true := by
  decide +kernel

private theorem pivotGroup062_leaf06 : FlatLead.scan pivotCheck 60000 80 = true := by
  decide +kernel

private theorem pivotGroup062_leaf07 : FlatLead.scan pivotCheck 60080 80 = true := by
  decide +kernel

private theorem pivotGroup062_leaf08 : FlatLead.scan pivotCheck 60160 80 = true := by
  decide +kernel

private theorem pivotGroup062_leaf09 : FlatLead.scan pivotCheck 60240 80 = true := by
  decide +kernel

private theorem pivotGroup062_leaf10 : FlatLead.scan pivotCheck 60320 80 = true := by
  decide +kernel

private theorem pivotGroup062_leaf11 : FlatLead.scan pivotCheck 60400 80 = true := by
  decide +kernel

theorem pivotGroup062 : FlatLead.scan pivotCheck 59520 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 59520) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 59520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 59520) (left := 80) (right := 160)
    pivotGroup062_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 59600) (left := 80) (right := 80)
    pivotGroup062_leaf01 pivotGroup062_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 59760) (left := 80) (right := 160)
    pivotGroup062_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 59840) (left := 80) (right := 80)
    pivotGroup062_leaf04 pivotGroup062_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 60000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 60000) (left := 80) (right := 160)
    pivotGroup062_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 60080) (left := 80) (right := 80)
    pivotGroup062_leaf07 pivotGroup062_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 60240) (left := 80) (right := 160)
    pivotGroup062_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 60320) (left := 80) (right := 80)
    pivotGroup062_leaf10 pivotGroup062_leaf11))))

end Elkies28.FinalProof
