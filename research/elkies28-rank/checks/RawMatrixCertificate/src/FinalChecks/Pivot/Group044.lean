import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup044_leaf00 : FlatLead.scan pivotCheck 42240 80 = true := by
  decide +kernel

private theorem pivotGroup044_leaf01 : FlatLead.scan pivotCheck 42320 80 = true := by
  decide +kernel

private theorem pivotGroup044_leaf02 : FlatLead.scan pivotCheck 42400 80 = true := by
  decide +kernel

private theorem pivotGroup044_leaf03 : FlatLead.scan pivotCheck 42480 80 = true := by
  decide +kernel

private theorem pivotGroup044_leaf04 : FlatLead.scan pivotCheck 42560 80 = true := by
  decide +kernel

private theorem pivotGroup044_leaf05 : FlatLead.scan pivotCheck 42640 80 = true := by
  decide +kernel

private theorem pivotGroup044_leaf06 : FlatLead.scan pivotCheck 42720 80 = true := by
  decide +kernel

private theorem pivotGroup044_leaf07 : FlatLead.scan pivotCheck 42800 80 = true := by
  decide +kernel

private theorem pivotGroup044_leaf08 : FlatLead.scan pivotCheck 42880 80 = true := by
  decide +kernel

private theorem pivotGroup044_leaf09 : FlatLead.scan pivotCheck 42960 80 = true := by
  decide +kernel

private theorem pivotGroup044_leaf10 : FlatLead.scan pivotCheck 43040 80 = true := by
  decide +kernel

private theorem pivotGroup044_leaf11 : FlatLead.scan pivotCheck 43120 80 = true := by
  decide +kernel

theorem pivotGroup044 : FlatLead.scan pivotCheck 42240 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 42240) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 42240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 42240) (left := 80) (right := 160)
    pivotGroup044_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 42320) (left := 80) (right := 80)
    pivotGroup044_leaf01 pivotGroup044_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 42480) (left := 80) (right := 160)
    pivotGroup044_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 42560) (left := 80) (right := 80)
    pivotGroup044_leaf04 pivotGroup044_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 42720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 42720) (left := 80) (right := 160)
    pivotGroup044_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 42800) (left := 80) (right := 80)
    pivotGroup044_leaf07 pivotGroup044_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 42960) (left := 80) (right := 160)
    pivotGroup044_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 43040) (left := 80) (right := 80)
    pivotGroup044_leaf10 pivotGroup044_leaf11))))

end Elkies28.FinalProof
