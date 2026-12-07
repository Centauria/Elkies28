import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup043_leaf00 : FlatLead.scan pivotCheck 41280 80 = true := by
  decide +kernel

private theorem pivotGroup043_leaf01 : FlatLead.scan pivotCheck 41360 80 = true := by
  decide +kernel

private theorem pivotGroup043_leaf02 : FlatLead.scan pivotCheck 41440 80 = true := by
  decide +kernel

private theorem pivotGroup043_leaf03 : FlatLead.scan pivotCheck 41520 80 = true := by
  decide +kernel

private theorem pivotGroup043_leaf04 : FlatLead.scan pivotCheck 41600 80 = true := by
  decide +kernel

private theorem pivotGroup043_leaf05 : FlatLead.scan pivotCheck 41680 80 = true := by
  decide +kernel

private theorem pivotGroup043_leaf06 : FlatLead.scan pivotCheck 41760 80 = true := by
  decide +kernel

private theorem pivotGroup043_leaf07 : FlatLead.scan pivotCheck 41840 80 = true := by
  decide +kernel

private theorem pivotGroup043_leaf08 : FlatLead.scan pivotCheck 41920 80 = true := by
  decide +kernel

private theorem pivotGroup043_leaf09 : FlatLead.scan pivotCheck 42000 80 = true := by
  decide +kernel

private theorem pivotGroup043_leaf10 : FlatLead.scan pivotCheck 42080 80 = true := by
  decide +kernel

private theorem pivotGroup043_leaf11 : FlatLead.scan pivotCheck 42160 80 = true := by
  decide +kernel

theorem pivotGroup043 : FlatLead.scan pivotCheck 41280 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 41280) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 41280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 41280) (left := 80) (right := 160)
    pivotGroup043_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 41360) (left := 80) (right := 80)
    pivotGroup043_leaf01 pivotGroup043_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 41520) (left := 80) (right := 160)
    pivotGroup043_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 41600) (left := 80) (right := 80)
    pivotGroup043_leaf04 pivotGroup043_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 41760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 41760) (left := 80) (right := 160)
    pivotGroup043_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 41840) (left := 80) (right := 80)
    pivotGroup043_leaf07 pivotGroup043_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 42000) (left := 80) (right := 160)
    pivotGroup043_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 42080) (left := 80) (right := 80)
    pivotGroup043_leaf10 pivotGroup043_leaf11))))

end Elkies28.FinalProof
