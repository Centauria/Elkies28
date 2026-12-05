import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup040_leaf00 : FlatLead.scan pivotCheck 38400 80 = true := by
  decide +kernel

private theorem pivotGroup040_leaf01 : FlatLead.scan pivotCheck 38480 80 = true := by
  decide +kernel

private theorem pivotGroup040_leaf02 : FlatLead.scan pivotCheck 38560 80 = true := by
  decide +kernel

private theorem pivotGroup040_leaf03 : FlatLead.scan pivotCheck 38640 80 = true := by
  decide +kernel

private theorem pivotGroup040_leaf04 : FlatLead.scan pivotCheck 38720 80 = true := by
  decide +kernel

private theorem pivotGroup040_leaf05 : FlatLead.scan pivotCheck 38800 80 = true := by
  decide +kernel

private theorem pivotGroup040_leaf06 : FlatLead.scan pivotCheck 38880 80 = true := by
  decide +kernel

private theorem pivotGroup040_leaf07 : FlatLead.scan pivotCheck 38960 80 = true := by
  decide +kernel

private theorem pivotGroup040_leaf08 : FlatLead.scan pivotCheck 39040 80 = true := by
  decide +kernel

private theorem pivotGroup040_leaf09 : FlatLead.scan pivotCheck 39120 80 = true := by
  decide +kernel

private theorem pivotGroup040_leaf10 : FlatLead.scan pivotCheck 39200 80 = true := by
  decide +kernel

private theorem pivotGroup040_leaf11 : FlatLead.scan pivotCheck 39280 80 = true := by
  decide +kernel

theorem pivotGroup040 : FlatLead.scan pivotCheck 38400 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 38400) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 38400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 38400) (left := 80) (right := 160)
    pivotGroup040_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 38480) (left := 80) (right := 80)
    pivotGroup040_leaf01 pivotGroup040_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 38640) (left := 80) (right := 160)
    pivotGroup040_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 38720) (left := 80) (right := 80)
    pivotGroup040_leaf04 pivotGroup040_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 38880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 38880) (left := 80) (right := 160)
    pivotGroup040_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 38960) (left := 80) (right := 80)
    pivotGroup040_leaf07 pivotGroup040_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 39120) (left := 80) (right := 160)
    pivotGroup040_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 39200) (left := 80) (right := 80)
    pivotGroup040_leaf10 pivotGroup040_leaf11))))

end Elkies28.FinalProof
