import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup071_leaf00 : FlatLead.scan pivotCheck 68160 80 = true := by
  decide +kernel

private theorem pivotGroup071_leaf01 : FlatLead.scan pivotCheck 68240 80 = true := by
  decide +kernel

private theorem pivotGroup071_leaf02 : FlatLead.scan pivotCheck 68320 80 = true := by
  decide +kernel

private theorem pivotGroup071_leaf03 : FlatLead.scan pivotCheck 68400 80 = true := by
  decide +kernel

private theorem pivotGroup071_leaf04 : FlatLead.scan pivotCheck 68480 80 = true := by
  decide +kernel

private theorem pivotGroup071_leaf05 : FlatLead.scan pivotCheck 68560 80 = true := by
  decide +kernel

private theorem pivotGroup071_leaf06 : FlatLead.scan pivotCheck 68640 80 = true := by
  decide +kernel

private theorem pivotGroup071_leaf07 : FlatLead.scan pivotCheck 68720 80 = true := by
  decide +kernel

private theorem pivotGroup071_leaf08 : FlatLead.scan pivotCheck 68800 80 = true := by
  decide +kernel

private theorem pivotGroup071_leaf09 : FlatLead.scan pivotCheck 68880 80 = true := by
  decide +kernel

private theorem pivotGroup071_leaf10 : FlatLead.scan pivotCheck 68960 80 = true := by
  decide +kernel

private theorem pivotGroup071_leaf11 : FlatLead.scan pivotCheck 69040 80 = true := by
  decide +kernel

theorem pivotGroup071 : FlatLead.scan pivotCheck 68160 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 68160) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 68160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 68160) (left := 80) (right := 160)
    pivotGroup071_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 68240) (left := 80) (right := 80)
    pivotGroup071_leaf01 pivotGroup071_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 68400) (left := 80) (right := 160)
    pivotGroup071_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 68480) (left := 80) (right := 80)
    pivotGroup071_leaf04 pivotGroup071_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 68640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 68640) (left := 80) (right := 160)
    pivotGroup071_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 68720) (left := 80) (right := 80)
    pivotGroup071_leaf07 pivotGroup071_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 68880) (left := 80) (right := 160)
    pivotGroup071_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 68960) (left := 80) (right := 80)
    pivotGroup071_leaf10 pivotGroup071_leaf11))))

end Elkies28.FinalProof
