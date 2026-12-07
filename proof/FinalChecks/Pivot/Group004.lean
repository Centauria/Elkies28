import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup004_leaf00 : FlatLead.scan pivotCheck 3840 80 = true := by
  decide +kernel

private theorem pivotGroup004_leaf01 : FlatLead.scan pivotCheck 3920 80 = true := by
  decide +kernel

private theorem pivotGroup004_leaf02 : FlatLead.scan pivotCheck 4000 80 = true := by
  decide +kernel

private theorem pivotGroup004_leaf03 : FlatLead.scan pivotCheck 4080 80 = true := by
  decide +kernel

private theorem pivotGroup004_leaf04 : FlatLead.scan pivotCheck 4160 80 = true := by
  decide +kernel

private theorem pivotGroup004_leaf05 : FlatLead.scan pivotCheck 4240 80 = true := by
  decide +kernel

private theorem pivotGroup004_leaf06 : FlatLead.scan pivotCheck 4320 80 = true := by
  decide +kernel

private theorem pivotGroup004_leaf07 : FlatLead.scan pivotCheck 4400 80 = true := by
  decide +kernel

private theorem pivotGroup004_leaf08 : FlatLead.scan pivotCheck 4480 80 = true := by
  decide +kernel

private theorem pivotGroup004_leaf09 : FlatLead.scan pivotCheck 4560 80 = true := by
  decide +kernel

private theorem pivotGroup004_leaf10 : FlatLead.scan pivotCheck 4640 80 = true := by
  decide +kernel

private theorem pivotGroup004_leaf11 : FlatLead.scan pivotCheck 4720 80 = true := by
  decide +kernel

theorem pivotGroup004 : FlatLead.scan pivotCheck 3840 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 3840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 3840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 3840) (left := 80) (right := 160)
    pivotGroup004_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 3920) (left := 80) (right := 80)
    pivotGroup004_leaf01 pivotGroup004_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 4080) (left := 80) (right := 160)
    pivotGroup004_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 4160) (left := 80) (right := 80)
    pivotGroup004_leaf04 pivotGroup004_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 4320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 4320) (left := 80) (right := 160)
    pivotGroup004_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 4400) (left := 80) (right := 80)
    pivotGroup004_leaf07 pivotGroup004_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 4560) (left := 80) (right := 160)
    pivotGroup004_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 4640) (left := 80) (right := 80)
    pivotGroup004_leaf10 pivotGroup004_leaf11))))

end Elkies28.FinalProof
