import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup005_leaf00 : FlatLead.scan pivotCheck 4800 80 = true := by
  decide +kernel

private theorem pivotGroup005_leaf01 : FlatLead.scan pivotCheck 4880 80 = true := by
  decide +kernel

private theorem pivotGroup005_leaf02 : FlatLead.scan pivotCheck 4960 80 = true := by
  decide +kernel

private theorem pivotGroup005_leaf03 : FlatLead.scan pivotCheck 5040 80 = true := by
  decide +kernel

private theorem pivotGroup005_leaf04 : FlatLead.scan pivotCheck 5120 80 = true := by
  decide +kernel

private theorem pivotGroup005_leaf05 : FlatLead.scan pivotCheck 5200 80 = true := by
  decide +kernel

private theorem pivotGroup005_leaf06 : FlatLead.scan pivotCheck 5280 80 = true := by
  decide +kernel

private theorem pivotGroup005_leaf07 : FlatLead.scan pivotCheck 5360 80 = true := by
  decide +kernel

private theorem pivotGroup005_leaf08 : FlatLead.scan pivotCheck 5440 80 = true := by
  decide +kernel

private theorem pivotGroup005_leaf09 : FlatLead.scan pivotCheck 5520 80 = true := by
  decide +kernel

private theorem pivotGroup005_leaf10 : FlatLead.scan pivotCheck 5600 80 = true := by
  decide +kernel

private theorem pivotGroup005_leaf11 : FlatLead.scan pivotCheck 5680 80 = true := by
  decide +kernel

theorem pivotGroup005 : FlatLead.scan pivotCheck 4800 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 4800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 4800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 4800) (left := 80) (right := 160)
    pivotGroup005_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 4880) (left := 80) (right := 80)
    pivotGroup005_leaf01 pivotGroup005_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 5040) (left := 80) (right := 160)
    pivotGroup005_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 5120) (left := 80) (right := 80)
    pivotGroup005_leaf04 pivotGroup005_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 5280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 5280) (left := 80) (right := 160)
    pivotGroup005_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 5360) (left := 80) (right := 80)
    pivotGroup005_leaf07 pivotGroup005_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 5520) (left := 80) (right := 160)
    pivotGroup005_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 5600) (left := 80) (right := 80)
    pivotGroup005_leaf10 pivotGroup005_leaf11))))

end Elkies28.FinalProof
