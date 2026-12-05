import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup051_leaf00 : FlatLead.scan pivotCheck 48960 80 = true := by
  decide +kernel

private theorem pivotGroup051_leaf01 : FlatLead.scan pivotCheck 49040 80 = true := by
  decide +kernel

private theorem pivotGroup051_leaf02 : FlatLead.scan pivotCheck 49120 80 = true := by
  decide +kernel

private theorem pivotGroup051_leaf03 : FlatLead.scan pivotCheck 49200 80 = true := by
  decide +kernel

private theorem pivotGroup051_leaf04 : FlatLead.scan pivotCheck 49280 80 = true := by
  decide +kernel

private theorem pivotGroup051_leaf05 : FlatLead.scan pivotCheck 49360 80 = true := by
  decide +kernel

private theorem pivotGroup051_leaf06 : FlatLead.scan pivotCheck 49440 80 = true := by
  decide +kernel

private theorem pivotGroup051_leaf07 : FlatLead.scan pivotCheck 49520 80 = true := by
  decide +kernel

private theorem pivotGroup051_leaf08 : FlatLead.scan pivotCheck 49600 80 = true := by
  decide +kernel

private theorem pivotGroup051_leaf09 : FlatLead.scan pivotCheck 49680 80 = true := by
  decide +kernel

private theorem pivotGroup051_leaf10 : FlatLead.scan pivotCheck 49760 80 = true := by
  decide +kernel

private theorem pivotGroup051_leaf11 : FlatLead.scan pivotCheck 49840 80 = true := by
  decide +kernel

theorem pivotGroup051 : FlatLead.scan pivotCheck 48960 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 48960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 48960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 48960) (left := 80) (right := 160)
    pivotGroup051_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 49040) (left := 80) (right := 80)
    pivotGroup051_leaf01 pivotGroup051_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 49200) (left := 80) (right := 160)
    pivotGroup051_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 49280) (left := 80) (right := 80)
    pivotGroup051_leaf04 pivotGroup051_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 49440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 49440) (left := 80) (right := 160)
    pivotGroup051_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 49520) (left := 80) (right := 80)
    pivotGroup051_leaf07 pivotGroup051_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 49680) (left := 80) (right := 160)
    pivotGroup051_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 49760) (left := 80) (right := 80)
    pivotGroup051_leaf10 pivotGroup051_leaf11))))

end Elkies28.FinalProof
