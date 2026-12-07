import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup048_leaf00 : FlatLead.scan pivotCheck 46080 80 = true := by
  decide +kernel

private theorem pivotGroup048_leaf01 : FlatLead.scan pivotCheck 46160 80 = true := by
  decide +kernel

private theorem pivotGroup048_leaf02 : FlatLead.scan pivotCheck 46240 80 = true := by
  decide +kernel

private theorem pivotGroup048_leaf03 : FlatLead.scan pivotCheck 46320 80 = true := by
  decide +kernel

private theorem pivotGroup048_leaf04 : FlatLead.scan pivotCheck 46400 80 = true := by
  decide +kernel

private theorem pivotGroup048_leaf05 : FlatLead.scan pivotCheck 46480 80 = true := by
  decide +kernel

private theorem pivotGroup048_leaf06 : FlatLead.scan pivotCheck 46560 80 = true := by
  decide +kernel

private theorem pivotGroup048_leaf07 : FlatLead.scan pivotCheck 46640 80 = true := by
  decide +kernel

private theorem pivotGroup048_leaf08 : FlatLead.scan pivotCheck 46720 80 = true := by
  decide +kernel

private theorem pivotGroup048_leaf09 : FlatLead.scan pivotCheck 46800 80 = true := by
  decide +kernel

private theorem pivotGroup048_leaf10 : FlatLead.scan pivotCheck 46880 80 = true := by
  decide +kernel

private theorem pivotGroup048_leaf11 : FlatLead.scan pivotCheck 46960 80 = true := by
  decide +kernel

theorem pivotGroup048 : FlatLead.scan pivotCheck 46080 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 46080) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 46080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 46080) (left := 80) (right := 160)
    pivotGroup048_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 46160) (left := 80) (right := 80)
    pivotGroup048_leaf01 pivotGroup048_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 46320) (left := 80) (right := 160)
    pivotGroup048_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 46400) (left := 80) (right := 80)
    pivotGroup048_leaf04 pivotGroup048_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 46560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 46560) (left := 80) (right := 160)
    pivotGroup048_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 46640) (left := 80) (right := 80)
    pivotGroup048_leaf07 pivotGroup048_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 46800) (left := 80) (right := 160)
    pivotGroup048_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 46880) (left := 80) (right := 80)
    pivotGroup048_leaf10 pivotGroup048_leaf11))))

end Elkies28.FinalProof
