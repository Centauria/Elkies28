import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup056_leaf00 : FlatLead.scan pivotCheck 53760 80 = true := by
  decide +kernel

private theorem pivotGroup056_leaf01 : FlatLead.scan pivotCheck 53840 80 = true := by
  decide +kernel

private theorem pivotGroup056_leaf02 : FlatLead.scan pivotCheck 53920 80 = true := by
  decide +kernel

private theorem pivotGroup056_leaf03 : FlatLead.scan pivotCheck 54000 80 = true := by
  decide +kernel

private theorem pivotGroup056_leaf04 : FlatLead.scan pivotCheck 54080 80 = true := by
  decide +kernel

private theorem pivotGroup056_leaf05 : FlatLead.scan pivotCheck 54160 80 = true := by
  decide +kernel

private theorem pivotGroup056_leaf06 : FlatLead.scan pivotCheck 54240 80 = true := by
  decide +kernel

private theorem pivotGroup056_leaf07 : FlatLead.scan pivotCheck 54320 80 = true := by
  decide +kernel

private theorem pivotGroup056_leaf08 : FlatLead.scan pivotCheck 54400 80 = true := by
  decide +kernel

private theorem pivotGroup056_leaf09 : FlatLead.scan pivotCheck 54480 80 = true := by
  decide +kernel

private theorem pivotGroup056_leaf10 : FlatLead.scan pivotCheck 54560 80 = true := by
  decide +kernel

private theorem pivotGroup056_leaf11 : FlatLead.scan pivotCheck 54640 80 = true := by
  decide +kernel

theorem pivotGroup056 : FlatLead.scan pivotCheck 53760 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 53760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 53760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 53760) (left := 80) (right := 160)
    pivotGroup056_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 53840) (left := 80) (right := 80)
    pivotGroup056_leaf01 pivotGroup056_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 54000) (left := 80) (right := 160)
    pivotGroup056_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 54080) (left := 80) (right := 80)
    pivotGroup056_leaf04 pivotGroup056_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 54240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 54240) (left := 80) (right := 160)
    pivotGroup056_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 54320) (left := 80) (right := 80)
    pivotGroup056_leaf07 pivotGroup056_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 54480) (left := 80) (right := 160)
    pivotGroup056_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 54560) (left := 80) (right := 80)
    pivotGroup056_leaf10 pivotGroup056_leaf11))))

end Elkies28.FinalProof
