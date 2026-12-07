import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup074_leaf00 : FlatLead.scan pivotCheck 71040 80 = true := by
  decide +kernel

private theorem pivotGroup074_leaf01 : FlatLead.scan pivotCheck 71120 80 = true := by
  decide +kernel

private theorem pivotGroup074_leaf02 : FlatLead.scan pivotCheck 71200 80 = true := by
  decide +kernel

private theorem pivotGroup074_leaf03 : FlatLead.scan pivotCheck 71280 80 = true := by
  decide +kernel

private theorem pivotGroup074_leaf04 : FlatLead.scan pivotCheck 71360 80 = true := by
  decide +kernel

private theorem pivotGroup074_leaf05 : FlatLead.scan pivotCheck 71440 80 = true := by
  decide +kernel

private theorem pivotGroup074_leaf06 : FlatLead.scan pivotCheck 71520 80 = true := by
  decide +kernel

private theorem pivotGroup074_leaf07 : FlatLead.scan pivotCheck 71600 80 = true := by
  decide +kernel

private theorem pivotGroup074_leaf08 : FlatLead.scan pivotCheck 71680 80 = true := by
  decide +kernel

private theorem pivotGroup074_leaf09 : FlatLead.scan pivotCheck 71760 80 = true := by
  decide +kernel

private theorem pivotGroup074_leaf10 : FlatLead.scan pivotCheck 71840 80 = true := by
  decide +kernel

private theorem pivotGroup074_leaf11 : FlatLead.scan pivotCheck 71920 80 = true := by
  decide +kernel

theorem pivotGroup074 : FlatLead.scan pivotCheck 71040 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 71040) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 71040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 71040) (left := 80) (right := 160)
    pivotGroup074_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 71120) (left := 80) (right := 80)
    pivotGroup074_leaf01 pivotGroup074_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 71280) (left := 80) (right := 160)
    pivotGroup074_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 71360) (left := 80) (right := 80)
    pivotGroup074_leaf04 pivotGroup074_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 71520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 71520) (left := 80) (right := 160)
    pivotGroup074_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 71600) (left := 80) (right := 80)
    pivotGroup074_leaf07 pivotGroup074_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 71760) (left := 80) (right := 160)
    pivotGroup074_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 71840) (left := 80) (right := 80)
    pivotGroup074_leaf10 pivotGroup074_leaf11))))

end Elkies28.FinalProof
