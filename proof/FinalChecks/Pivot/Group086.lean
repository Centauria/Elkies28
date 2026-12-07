import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup086_leaf00 : FlatLead.scan pivotCheck 82560 80 = true := by
  decide +kernel

private theorem pivotGroup086_leaf01 : FlatLead.scan pivotCheck 82640 80 = true := by
  decide +kernel

private theorem pivotGroup086_leaf02 : FlatLead.scan pivotCheck 82720 80 = true := by
  decide +kernel

private theorem pivotGroup086_leaf03 : FlatLead.scan pivotCheck 82800 80 = true := by
  decide +kernel

private theorem pivotGroup086_leaf04 : FlatLead.scan pivotCheck 82880 80 = true := by
  decide +kernel

private theorem pivotGroup086_leaf05 : FlatLead.scan pivotCheck 82960 80 = true := by
  decide +kernel

private theorem pivotGroup086_leaf06 : FlatLead.scan pivotCheck 83040 80 = true := by
  decide +kernel

private theorem pivotGroup086_leaf07 : FlatLead.scan pivotCheck 83120 80 = true := by
  decide +kernel

private theorem pivotGroup086_leaf08 : FlatLead.scan pivotCheck 83200 80 = true := by
  decide +kernel

private theorem pivotGroup086_leaf09 : FlatLead.scan pivotCheck 83280 80 = true := by
  decide +kernel

private theorem pivotGroup086_leaf10 : FlatLead.scan pivotCheck 83360 58 = true := by
  decide +kernel

theorem pivotGroup086 : FlatLead.scan pivotCheck 82560 858 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 82560) (left := 400) (right := 458)
    (FlatLead.scan_join (check := pivotCheck) (start := 82560) (left := 160) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 82560) (left := 80) (right := 80)
    pivotGroup086_leaf00 pivotGroup086_leaf01) (FlatLead.scan_join (check := pivotCheck) (start := 82720) (left := 80) (right := 160)
    pivotGroup086_leaf02 (FlatLead.scan_join (check := pivotCheck) (start := 82800) (left := 80) (right := 80)
    pivotGroup086_leaf03 pivotGroup086_leaf04))) (FlatLead.scan_join (check := pivotCheck) (start := 82960) (left := 240) (right := 218)
    (FlatLead.scan_join (check := pivotCheck) (start := 82960) (left := 80) (right := 160)
    pivotGroup086_leaf05 (FlatLead.scan_join (check := pivotCheck) (start := 83040) (left := 80) (right := 80)
    pivotGroup086_leaf06 pivotGroup086_leaf07)) (FlatLead.scan_join (check := pivotCheck) (start := 83200) (left := 80) (right := 138)
    pivotGroup086_leaf08 (FlatLead.scan_join (check := pivotCheck) (start := 83280) (left := 80) (right := 58)
    pivotGroup086_leaf09 pivotGroup086_leaf10))))

end Elkies28.FinalProof
