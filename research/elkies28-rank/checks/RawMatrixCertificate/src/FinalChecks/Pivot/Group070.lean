import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup070_leaf00 : FlatLead.scan pivotCheck 67200 80 = true := by
  decide +kernel

private theorem pivotGroup070_leaf01 : FlatLead.scan pivotCheck 67280 80 = true := by
  decide +kernel

private theorem pivotGroup070_leaf02 : FlatLead.scan pivotCheck 67360 80 = true := by
  decide +kernel

private theorem pivotGroup070_leaf03 : FlatLead.scan pivotCheck 67440 80 = true := by
  decide +kernel

private theorem pivotGroup070_leaf04 : FlatLead.scan pivotCheck 67520 80 = true := by
  decide +kernel

private theorem pivotGroup070_leaf05 : FlatLead.scan pivotCheck 67600 80 = true := by
  decide +kernel

private theorem pivotGroup070_leaf06 : FlatLead.scan pivotCheck 67680 80 = true := by
  decide +kernel

private theorem pivotGroup070_leaf07 : FlatLead.scan pivotCheck 67760 80 = true := by
  decide +kernel

private theorem pivotGroup070_leaf08 : FlatLead.scan pivotCheck 67840 80 = true := by
  decide +kernel

private theorem pivotGroup070_leaf09 : FlatLead.scan pivotCheck 67920 80 = true := by
  decide +kernel

private theorem pivotGroup070_leaf10 : FlatLead.scan pivotCheck 68000 80 = true := by
  decide +kernel

private theorem pivotGroup070_leaf11 : FlatLead.scan pivotCheck 68080 80 = true := by
  decide +kernel

theorem pivotGroup070 : FlatLead.scan pivotCheck 67200 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 67200) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 67200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 67200) (left := 80) (right := 160)
    pivotGroup070_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 67280) (left := 80) (right := 80)
    pivotGroup070_leaf01 pivotGroup070_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 67440) (left := 80) (right := 160)
    pivotGroup070_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 67520) (left := 80) (right := 80)
    pivotGroup070_leaf04 pivotGroup070_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 67680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 67680) (left := 80) (right := 160)
    pivotGroup070_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 67760) (left := 80) (right := 80)
    pivotGroup070_leaf07 pivotGroup070_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 67920) (left := 80) (right := 160)
    pivotGroup070_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 68000) (left := 80) (right := 80)
    pivotGroup070_leaf10 pivotGroup070_leaf11))))

end Elkies28.FinalProof
