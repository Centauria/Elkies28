import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup045_leaf00 : FlatLead.scan pivotCheck 43200 80 = true := by
  decide +kernel

private theorem pivotGroup045_leaf01 : FlatLead.scan pivotCheck 43280 80 = true := by
  decide +kernel

private theorem pivotGroup045_leaf02 : FlatLead.scan pivotCheck 43360 80 = true := by
  decide +kernel

private theorem pivotGroup045_leaf03 : FlatLead.scan pivotCheck 43440 80 = true := by
  decide +kernel

private theorem pivotGroup045_leaf04 : FlatLead.scan pivotCheck 43520 80 = true := by
  decide +kernel

private theorem pivotGroup045_leaf05 : FlatLead.scan pivotCheck 43600 80 = true := by
  decide +kernel

private theorem pivotGroup045_leaf06 : FlatLead.scan pivotCheck 43680 80 = true := by
  decide +kernel

private theorem pivotGroup045_leaf07 : FlatLead.scan pivotCheck 43760 80 = true := by
  decide +kernel

private theorem pivotGroup045_leaf08 : FlatLead.scan pivotCheck 43840 80 = true := by
  decide +kernel

private theorem pivotGroup045_leaf09 : FlatLead.scan pivotCheck 43920 80 = true := by
  decide +kernel

private theorem pivotGroup045_leaf10 : FlatLead.scan pivotCheck 44000 80 = true := by
  decide +kernel

private theorem pivotGroup045_leaf11 : FlatLead.scan pivotCheck 44080 80 = true := by
  decide +kernel

theorem pivotGroup045 : FlatLead.scan pivotCheck 43200 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 43200) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 43200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 43200) (left := 80) (right := 160)
    pivotGroup045_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 43280) (left := 80) (right := 80)
    pivotGroup045_leaf01 pivotGroup045_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 43440) (left := 80) (right := 160)
    pivotGroup045_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 43520) (left := 80) (right := 80)
    pivotGroup045_leaf04 pivotGroup045_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 43680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 43680) (left := 80) (right := 160)
    pivotGroup045_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 43760) (left := 80) (right := 80)
    pivotGroup045_leaf07 pivotGroup045_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 43920) (left := 80) (right := 160)
    pivotGroup045_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 44000) (left := 80) (right := 80)
    pivotGroup045_leaf10 pivotGroup045_leaf11))))

end Elkies28.FinalProof
