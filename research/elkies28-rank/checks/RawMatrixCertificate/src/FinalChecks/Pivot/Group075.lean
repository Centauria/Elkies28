import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup075_leaf00 : FlatLead.scan pivotCheck 72000 80 = true := by
  decide +kernel

private theorem pivotGroup075_leaf01 : FlatLead.scan pivotCheck 72080 80 = true := by
  decide +kernel

private theorem pivotGroup075_leaf02 : FlatLead.scan pivotCheck 72160 80 = true := by
  decide +kernel

private theorem pivotGroup075_leaf03 : FlatLead.scan pivotCheck 72240 80 = true := by
  decide +kernel

private theorem pivotGroup075_leaf04 : FlatLead.scan pivotCheck 72320 80 = true := by
  decide +kernel

private theorem pivotGroup075_leaf05 : FlatLead.scan pivotCheck 72400 80 = true := by
  decide +kernel

private theorem pivotGroup075_leaf06 : FlatLead.scan pivotCheck 72480 80 = true := by
  decide +kernel

private theorem pivotGroup075_leaf07 : FlatLead.scan pivotCheck 72560 80 = true := by
  decide +kernel

private theorem pivotGroup075_leaf08 : FlatLead.scan pivotCheck 72640 80 = true := by
  decide +kernel

private theorem pivotGroup075_leaf09 : FlatLead.scan pivotCheck 72720 80 = true := by
  decide +kernel

private theorem pivotGroup075_leaf10 : FlatLead.scan pivotCheck 72800 80 = true := by
  decide +kernel

private theorem pivotGroup075_leaf11 : FlatLead.scan pivotCheck 72880 80 = true := by
  decide +kernel

theorem pivotGroup075 : FlatLead.scan pivotCheck 72000 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 72000) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 72000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 72000) (left := 80) (right := 160)
    pivotGroup075_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 72080) (left := 80) (right := 80)
    pivotGroup075_leaf01 pivotGroup075_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 72240) (left := 80) (right := 160)
    pivotGroup075_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 72320) (left := 80) (right := 80)
    pivotGroup075_leaf04 pivotGroup075_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 72480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 72480) (left := 80) (right := 160)
    pivotGroup075_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 72560) (left := 80) (right := 80)
    pivotGroup075_leaf07 pivotGroup075_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 72720) (left := 80) (right := 160)
    pivotGroup075_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 72800) (left := 80) (right := 80)
    pivotGroup075_leaf10 pivotGroup075_leaf11))))

end Elkies28.FinalProof
