import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup059_leaf00 : FlatLead.scan pivotCheck 56640 80 = true := by
  decide +kernel

private theorem pivotGroup059_leaf01 : FlatLead.scan pivotCheck 56720 80 = true := by
  decide +kernel

private theorem pivotGroup059_leaf02 : FlatLead.scan pivotCheck 56800 80 = true := by
  decide +kernel

private theorem pivotGroup059_leaf03 : FlatLead.scan pivotCheck 56880 80 = true := by
  decide +kernel

private theorem pivotGroup059_leaf04 : FlatLead.scan pivotCheck 56960 80 = true := by
  decide +kernel

private theorem pivotGroup059_leaf05 : FlatLead.scan pivotCheck 57040 80 = true := by
  decide +kernel

private theorem pivotGroup059_leaf06 : FlatLead.scan pivotCheck 57120 80 = true := by
  decide +kernel

private theorem pivotGroup059_leaf07 : FlatLead.scan pivotCheck 57200 80 = true := by
  decide +kernel

private theorem pivotGroup059_leaf08 : FlatLead.scan pivotCheck 57280 80 = true := by
  decide +kernel

private theorem pivotGroup059_leaf09 : FlatLead.scan pivotCheck 57360 80 = true := by
  decide +kernel

private theorem pivotGroup059_leaf10 : FlatLead.scan pivotCheck 57440 80 = true := by
  decide +kernel

private theorem pivotGroup059_leaf11 : FlatLead.scan pivotCheck 57520 80 = true := by
  decide +kernel

theorem pivotGroup059 : FlatLead.scan pivotCheck 56640 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 56640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 56640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 56640) (left := 80) (right := 160)
    pivotGroup059_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 56720) (left := 80) (right := 80)
    pivotGroup059_leaf01 pivotGroup059_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 56880) (left := 80) (right := 160)
    pivotGroup059_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 56960) (left := 80) (right := 80)
    pivotGroup059_leaf04 pivotGroup059_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 57120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 57120) (left := 80) (right := 160)
    pivotGroup059_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 57200) (left := 80) (right := 80)
    pivotGroup059_leaf07 pivotGroup059_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 57360) (left := 80) (right := 160)
    pivotGroup059_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 57440) (left := 80) (right := 80)
    pivotGroup059_leaf10 pivotGroup059_leaf11))))

end Elkies28.FinalProof
