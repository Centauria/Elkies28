import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup042_leaf00 : FlatLead.scan pivotCheck 40320 80 = true := by
  decide +kernel

private theorem pivotGroup042_leaf01 : FlatLead.scan pivotCheck 40400 80 = true := by
  decide +kernel

private theorem pivotGroup042_leaf02 : FlatLead.scan pivotCheck 40480 80 = true := by
  decide +kernel

private theorem pivotGroup042_leaf03 : FlatLead.scan pivotCheck 40560 80 = true := by
  decide +kernel

private theorem pivotGroup042_leaf04 : FlatLead.scan pivotCheck 40640 80 = true := by
  decide +kernel

private theorem pivotGroup042_leaf05 : FlatLead.scan pivotCheck 40720 80 = true := by
  decide +kernel

private theorem pivotGroup042_leaf06 : FlatLead.scan pivotCheck 40800 80 = true := by
  decide +kernel

private theorem pivotGroup042_leaf07 : FlatLead.scan pivotCheck 40880 80 = true := by
  decide +kernel

private theorem pivotGroup042_leaf08 : FlatLead.scan pivotCheck 40960 80 = true := by
  decide +kernel

private theorem pivotGroup042_leaf09 : FlatLead.scan pivotCheck 41040 80 = true := by
  decide +kernel

private theorem pivotGroup042_leaf10 : FlatLead.scan pivotCheck 41120 80 = true := by
  decide +kernel

private theorem pivotGroup042_leaf11 : FlatLead.scan pivotCheck 41200 80 = true := by
  decide +kernel

theorem pivotGroup042 : FlatLead.scan pivotCheck 40320 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 40320) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 40320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 40320) (left := 80) (right := 160)
    pivotGroup042_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 40400) (left := 80) (right := 80)
    pivotGroup042_leaf01 pivotGroup042_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 40560) (left := 80) (right := 160)
    pivotGroup042_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 40640) (left := 80) (right := 80)
    pivotGroup042_leaf04 pivotGroup042_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 40800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 40800) (left := 80) (right := 160)
    pivotGroup042_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 40880) (left := 80) (right := 80)
    pivotGroup042_leaf07 pivotGroup042_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 41040) (left := 80) (right := 160)
    pivotGroup042_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 41120) (left := 80) (right := 80)
    pivotGroup042_leaf10 pivotGroup042_leaf11))))

end Elkies28.FinalProof
