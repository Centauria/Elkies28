import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup029_leaf00 : FlatLead.scan pivotCheck 27840 80 = true := by
  decide +kernel

private theorem pivotGroup029_leaf01 : FlatLead.scan pivotCheck 27920 80 = true := by
  decide +kernel

private theorem pivotGroup029_leaf02 : FlatLead.scan pivotCheck 28000 80 = true := by
  decide +kernel

private theorem pivotGroup029_leaf03 : FlatLead.scan pivotCheck 28080 80 = true := by
  decide +kernel

private theorem pivotGroup029_leaf04 : FlatLead.scan pivotCheck 28160 80 = true := by
  decide +kernel

private theorem pivotGroup029_leaf05 : FlatLead.scan pivotCheck 28240 80 = true := by
  decide +kernel

private theorem pivotGroup029_leaf06 : FlatLead.scan pivotCheck 28320 80 = true := by
  decide +kernel

private theorem pivotGroup029_leaf07 : FlatLead.scan pivotCheck 28400 80 = true := by
  decide +kernel

private theorem pivotGroup029_leaf08 : FlatLead.scan pivotCheck 28480 80 = true := by
  decide +kernel

private theorem pivotGroup029_leaf09 : FlatLead.scan pivotCheck 28560 80 = true := by
  decide +kernel

private theorem pivotGroup029_leaf10 : FlatLead.scan pivotCheck 28640 80 = true := by
  decide +kernel

private theorem pivotGroup029_leaf11 : FlatLead.scan pivotCheck 28720 80 = true := by
  decide +kernel

theorem pivotGroup029 : FlatLead.scan pivotCheck 27840 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 27840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 27840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 27840) (left := 80) (right := 160)
    pivotGroup029_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 27920) (left := 80) (right := 80)
    pivotGroup029_leaf01 pivotGroup029_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 28080) (left := 80) (right := 160)
    pivotGroup029_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 28160) (left := 80) (right := 80)
    pivotGroup029_leaf04 pivotGroup029_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 28320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 28320) (left := 80) (right := 160)
    pivotGroup029_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 28400) (left := 80) (right := 80)
    pivotGroup029_leaf07 pivotGroup029_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 28560) (left := 80) (right := 160)
    pivotGroup029_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 28640) (left := 80) (right := 80)
    pivotGroup029_leaf10 pivotGroup029_leaf11))))

end Elkies28.FinalProof
