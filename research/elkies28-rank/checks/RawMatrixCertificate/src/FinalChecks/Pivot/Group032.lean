import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup032_leaf00 : FlatLead.scan pivotCheck 30720 80 = true := by
  decide +kernel

private theorem pivotGroup032_leaf01 : FlatLead.scan pivotCheck 30800 80 = true := by
  decide +kernel

private theorem pivotGroup032_leaf02 : FlatLead.scan pivotCheck 30880 80 = true := by
  decide +kernel

private theorem pivotGroup032_leaf03 : FlatLead.scan pivotCheck 30960 80 = true := by
  decide +kernel

private theorem pivotGroup032_leaf04 : FlatLead.scan pivotCheck 31040 80 = true := by
  decide +kernel

private theorem pivotGroup032_leaf05 : FlatLead.scan pivotCheck 31120 80 = true := by
  decide +kernel

private theorem pivotGroup032_leaf06 : FlatLead.scan pivotCheck 31200 80 = true := by
  decide +kernel

private theorem pivotGroup032_leaf07 : FlatLead.scan pivotCheck 31280 80 = true := by
  decide +kernel

private theorem pivotGroup032_leaf08 : FlatLead.scan pivotCheck 31360 80 = true := by
  decide +kernel

private theorem pivotGroup032_leaf09 : FlatLead.scan pivotCheck 31440 80 = true := by
  decide +kernel

private theorem pivotGroup032_leaf10 : FlatLead.scan pivotCheck 31520 80 = true := by
  decide +kernel

private theorem pivotGroup032_leaf11 : FlatLead.scan pivotCheck 31600 80 = true := by
  decide +kernel

theorem pivotGroup032 : FlatLead.scan pivotCheck 30720 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 30720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 30720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 30720) (left := 80) (right := 160)
    pivotGroup032_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 30800) (left := 80) (right := 80)
    pivotGroup032_leaf01 pivotGroup032_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 30960) (left := 80) (right := 160)
    pivotGroup032_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 31040) (left := 80) (right := 80)
    pivotGroup032_leaf04 pivotGroup032_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 31200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 31200) (left := 80) (right := 160)
    pivotGroup032_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 31280) (left := 80) (right := 80)
    pivotGroup032_leaf07 pivotGroup032_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 31440) (left := 80) (right := 160)
    pivotGroup032_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 31520) (left := 80) (right := 80)
    pivotGroup032_leaf10 pivotGroup032_leaf11))))

end Elkies28.FinalProof
