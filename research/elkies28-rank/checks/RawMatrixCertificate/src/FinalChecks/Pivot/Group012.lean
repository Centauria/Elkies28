import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup012_leaf00 : FlatLead.scan pivotCheck 11520 80 = true := by
  decide +kernel

private theorem pivotGroup012_leaf01 : FlatLead.scan pivotCheck 11600 80 = true := by
  decide +kernel

private theorem pivotGroup012_leaf02 : FlatLead.scan pivotCheck 11680 80 = true := by
  decide +kernel

private theorem pivotGroup012_leaf03 : FlatLead.scan pivotCheck 11760 80 = true := by
  decide +kernel

private theorem pivotGroup012_leaf04 : FlatLead.scan pivotCheck 11840 80 = true := by
  decide +kernel

private theorem pivotGroup012_leaf05 : FlatLead.scan pivotCheck 11920 80 = true := by
  decide +kernel

private theorem pivotGroup012_leaf06 : FlatLead.scan pivotCheck 12000 80 = true := by
  decide +kernel

private theorem pivotGroup012_leaf07 : FlatLead.scan pivotCheck 12080 80 = true := by
  decide +kernel

private theorem pivotGroup012_leaf08 : FlatLead.scan pivotCheck 12160 80 = true := by
  decide +kernel

private theorem pivotGroup012_leaf09 : FlatLead.scan pivotCheck 12240 80 = true := by
  decide +kernel

private theorem pivotGroup012_leaf10 : FlatLead.scan pivotCheck 12320 80 = true := by
  decide +kernel

private theorem pivotGroup012_leaf11 : FlatLead.scan pivotCheck 12400 80 = true := by
  decide +kernel

theorem pivotGroup012 : FlatLead.scan pivotCheck 11520 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 11520) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 11520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 11520) (left := 80) (right := 160)
    pivotGroup012_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 11600) (left := 80) (right := 80)
    pivotGroup012_leaf01 pivotGroup012_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 11760) (left := 80) (right := 160)
    pivotGroup012_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 11840) (left := 80) (right := 80)
    pivotGroup012_leaf04 pivotGroup012_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 12000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 12000) (left := 80) (right := 160)
    pivotGroup012_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 12080) (left := 80) (right := 80)
    pivotGroup012_leaf07 pivotGroup012_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 12240) (left := 80) (right := 160)
    pivotGroup012_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 12320) (left := 80) (right := 80)
    pivotGroup012_leaf10 pivotGroup012_leaf11))))

end Elkies28.FinalProof
