import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup028_leaf00 : FlatLead.scan pivotCheck 26880 80 = true := by
  decide +kernel

private theorem pivotGroup028_leaf01 : FlatLead.scan pivotCheck 26960 80 = true := by
  decide +kernel

private theorem pivotGroup028_leaf02 : FlatLead.scan pivotCheck 27040 80 = true := by
  decide +kernel

private theorem pivotGroup028_leaf03 : FlatLead.scan pivotCheck 27120 80 = true := by
  decide +kernel

private theorem pivotGroup028_leaf04 : FlatLead.scan pivotCheck 27200 80 = true := by
  decide +kernel

private theorem pivotGroup028_leaf05 : FlatLead.scan pivotCheck 27280 80 = true := by
  decide +kernel

private theorem pivotGroup028_leaf06 : FlatLead.scan pivotCheck 27360 80 = true := by
  decide +kernel

private theorem pivotGroup028_leaf07 : FlatLead.scan pivotCheck 27440 80 = true := by
  decide +kernel

private theorem pivotGroup028_leaf08 : FlatLead.scan pivotCheck 27520 80 = true := by
  decide +kernel

private theorem pivotGroup028_leaf09 : FlatLead.scan pivotCheck 27600 80 = true := by
  decide +kernel

private theorem pivotGroup028_leaf10 : FlatLead.scan pivotCheck 27680 80 = true := by
  decide +kernel

private theorem pivotGroup028_leaf11 : FlatLead.scan pivotCheck 27760 80 = true := by
  decide +kernel

theorem pivotGroup028 : FlatLead.scan pivotCheck 26880 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 26880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 26880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 26880) (left := 80) (right := 160)
    pivotGroup028_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 26960) (left := 80) (right := 80)
    pivotGroup028_leaf01 pivotGroup028_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 27120) (left := 80) (right := 160)
    pivotGroup028_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 27200) (left := 80) (right := 80)
    pivotGroup028_leaf04 pivotGroup028_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 27360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 27360) (left := 80) (right := 160)
    pivotGroup028_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 27440) (left := 80) (right := 80)
    pivotGroup028_leaf07 pivotGroup028_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 27600) (left := 80) (right := 160)
    pivotGroup028_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 27680) (left := 80) (right := 80)
    pivotGroup028_leaf10 pivotGroup028_leaf11))))

end Elkies28.FinalProof
