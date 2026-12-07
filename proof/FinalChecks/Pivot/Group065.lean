import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup065_leaf00 : FlatLead.scan pivotCheck 62400 80 = true := by
  decide +kernel

private theorem pivotGroup065_leaf01 : FlatLead.scan pivotCheck 62480 80 = true := by
  decide +kernel

private theorem pivotGroup065_leaf02 : FlatLead.scan pivotCheck 62560 80 = true := by
  decide +kernel

private theorem pivotGroup065_leaf03 : FlatLead.scan pivotCheck 62640 80 = true := by
  decide +kernel

private theorem pivotGroup065_leaf04 : FlatLead.scan pivotCheck 62720 80 = true := by
  decide +kernel

private theorem pivotGroup065_leaf05 : FlatLead.scan pivotCheck 62800 80 = true := by
  decide +kernel

private theorem pivotGroup065_leaf06 : FlatLead.scan pivotCheck 62880 80 = true := by
  decide +kernel

private theorem pivotGroup065_leaf07 : FlatLead.scan pivotCheck 62960 80 = true := by
  decide +kernel

private theorem pivotGroup065_leaf08 : FlatLead.scan pivotCheck 63040 80 = true := by
  decide +kernel

private theorem pivotGroup065_leaf09 : FlatLead.scan pivotCheck 63120 80 = true := by
  decide +kernel

private theorem pivotGroup065_leaf10 : FlatLead.scan pivotCheck 63200 80 = true := by
  decide +kernel

private theorem pivotGroup065_leaf11 : FlatLead.scan pivotCheck 63280 80 = true := by
  decide +kernel

theorem pivotGroup065 : FlatLead.scan pivotCheck 62400 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 62400) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 62400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 62400) (left := 80) (right := 160)
    pivotGroup065_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 62480) (left := 80) (right := 80)
    pivotGroup065_leaf01 pivotGroup065_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 62640) (left := 80) (right := 160)
    pivotGroup065_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 62720) (left := 80) (right := 80)
    pivotGroup065_leaf04 pivotGroup065_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 62880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 62880) (left := 80) (right := 160)
    pivotGroup065_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 62960) (left := 80) (right := 80)
    pivotGroup065_leaf07 pivotGroup065_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 63120) (left := 80) (right := 160)
    pivotGroup065_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 63200) (left := 80) (right := 80)
    pivotGroup065_leaf10 pivotGroup065_leaf11))))

end Elkies28.FinalProof
