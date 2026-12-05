import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup072_leaf00 : FlatLead.scan pivotCheck 69120 80 = true := by
  decide +kernel

private theorem pivotGroup072_leaf01 : FlatLead.scan pivotCheck 69200 80 = true := by
  decide +kernel

private theorem pivotGroup072_leaf02 : FlatLead.scan pivotCheck 69280 80 = true := by
  decide +kernel

private theorem pivotGroup072_leaf03 : FlatLead.scan pivotCheck 69360 80 = true := by
  decide +kernel

private theorem pivotGroup072_leaf04 : FlatLead.scan pivotCheck 69440 80 = true := by
  decide +kernel

private theorem pivotGroup072_leaf05 : FlatLead.scan pivotCheck 69520 80 = true := by
  decide +kernel

private theorem pivotGroup072_leaf06 : FlatLead.scan pivotCheck 69600 80 = true := by
  decide +kernel

private theorem pivotGroup072_leaf07 : FlatLead.scan pivotCheck 69680 80 = true := by
  decide +kernel

private theorem pivotGroup072_leaf08 : FlatLead.scan pivotCheck 69760 80 = true := by
  decide +kernel

private theorem pivotGroup072_leaf09 : FlatLead.scan pivotCheck 69840 80 = true := by
  decide +kernel

private theorem pivotGroup072_leaf10 : FlatLead.scan pivotCheck 69920 80 = true := by
  decide +kernel

private theorem pivotGroup072_leaf11 : FlatLead.scan pivotCheck 70000 80 = true := by
  decide +kernel

theorem pivotGroup072 : FlatLead.scan pivotCheck 69120 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 69120) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 69120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 69120) (left := 80) (right := 160)
    pivotGroup072_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 69200) (left := 80) (right := 80)
    pivotGroup072_leaf01 pivotGroup072_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 69360) (left := 80) (right := 160)
    pivotGroup072_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 69440) (left := 80) (right := 80)
    pivotGroup072_leaf04 pivotGroup072_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 69600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 69600) (left := 80) (right := 160)
    pivotGroup072_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 69680) (left := 80) (right := 80)
    pivotGroup072_leaf07 pivotGroup072_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 69840) (left := 80) (right := 160)
    pivotGroup072_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 69920) (left := 80) (right := 80)
    pivotGroup072_leaf10 pivotGroup072_leaf11))))

end Elkies28.FinalProof
