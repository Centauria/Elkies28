import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup014_leaf00 : FlatLead.scan pivotCheck 13440 80 = true := by
  decide +kernel

private theorem pivotGroup014_leaf01 : FlatLead.scan pivotCheck 13520 80 = true := by
  decide +kernel

private theorem pivotGroup014_leaf02 : FlatLead.scan pivotCheck 13600 80 = true := by
  decide +kernel

private theorem pivotGroup014_leaf03 : FlatLead.scan pivotCheck 13680 80 = true := by
  decide +kernel

private theorem pivotGroup014_leaf04 : FlatLead.scan pivotCheck 13760 80 = true := by
  decide +kernel

private theorem pivotGroup014_leaf05 : FlatLead.scan pivotCheck 13840 80 = true := by
  decide +kernel

private theorem pivotGroup014_leaf06 : FlatLead.scan pivotCheck 13920 80 = true := by
  decide +kernel

private theorem pivotGroup014_leaf07 : FlatLead.scan pivotCheck 14000 80 = true := by
  decide +kernel

private theorem pivotGroup014_leaf08 : FlatLead.scan pivotCheck 14080 80 = true := by
  decide +kernel

private theorem pivotGroup014_leaf09 : FlatLead.scan pivotCheck 14160 80 = true := by
  decide +kernel

private theorem pivotGroup014_leaf10 : FlatLead.scan pivotCheck 14240 80 = true := by
  decide +kernel

private theorem pivotGroup014_leaf11 : FlatLead.scan pivotCheck 14320 80 = true := by
  decide +kernel

theorem pivotGroup014 : FlatLead.scan pivotCheck 13440 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 13440) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 13440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 13440) (left := 80) (right := 160)
    pivotGroup014_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 13520) (left := 80) (right := 80)
    pivotGroup014_leaf01 pivotGroup014_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 13680) (left := 80) (right := 160)
    pivotGroup014_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 13760) (left := 80) (right := 80)
    pivotGroup014_leaf04 pivotGroup014_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 13920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 13920) (left := 80) (right := 160)
    pivotGroup014_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 14000) (left := 80) (right := 80)
    pivotGroup014_leaf07 pivotGroup014_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 14160) (left := 80) (right := 160)
    pivotGroup014_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 14240) (left := 80) (right := 80)
    pivotGroup014_leaf10 pivotGroup014_leaf11))))

end Elkies28.FinalProof
