import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup033_leaf00 : FlatLead.scan pivotCheck 31680 80 = true := by
  decide +kernel

private theorem pivotGroup033_leaf01 : FlatLead.scan pivotCheck 31760 80 = true := by
  decide +kernel

private theorem pivotGroup033_leaf02 : FlatLead.scan pivotCheck 31840 80 = true := by
  decide +kernel

private theorem pivotGroup033_leaf03 : FlatLead.scan pivotCheck 31920 80 = true := by
  decide +kernel

private theorem pivotGroup033_leaf04 : FlatLead.scan pivotCheck 32000 80 = true := by
  decide +kernel

private theorem pivotGroup033_leaf05 : FlatLead.scan pivotCheck 32080 80 = true := by
  decide +kernel

private theorem pivotGroup033_leaf06 : FlatLead.scan pivotCheck 32160 80 = true := by
  decide +kernel

private theorem pivotGroup033_leaf07 : FlatLead.scan pivotCheck 32240 80 = true := by
  decide +kernel

private theorem pivotGroup033_leaf08 : FlatLead.scan pivotCheck 32320 80 = true := by
  decide +kernel

private theorem pivotGroup033_leaf09 : FlatLead.scan pivotCheck 32400 80 = true := by
  decide +kernel

private theorem pivotGroup033_leaf10 : FlatLead.scan pivotCheck 32480 80 = true := by
  decide +kernel

private theorem pivotGroup033_leaf11 : FlatLead.scan pivotCheck 32560 80 = true := by
  decide +kernel

theorem pivotGroup033 : FlatLead.scan pivotCheck 31680 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 31680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 31680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 31680) (left := 80) (right := 160)
    pivotGroup033_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 31760) (left := 80) (right := 80)
    pivotGroup033_leaf01 pivotGroup033_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 31920) (left := 80) (right := 160)
    pivotGroup033_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 32000) (left := 80) (right := 80)
    pivotGroup033_leaf04 pivotGroup033_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 32160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 32160) (left := 80) (right := 160)
    pivotGroup033_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 32240) (left := 80) (right := 80)
    pivotGroup033_leaf07 pivotGroup033_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 32400) (left := 80) (right := 160)
    pivotGroup033_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 32480) (left := 80) (right := 80)
    pivotGroup033_leaf10 pivotGroup033_leaf11))))

end Elkies28.FinalProof
