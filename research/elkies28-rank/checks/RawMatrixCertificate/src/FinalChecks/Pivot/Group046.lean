import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup046_leaf00 : FlatLead.scan pivotCheck 44160 80 = true := by
  decide +kernel

private theorem pivotGroup046_leaf01 : FlatLead.scan pivotCheck 44240 80 = true := by
  decide +kernel

private theorem pivotGroup046_leaf02 : FlatLead.scan pivotCheck 44320 80 = true := by
  decide +kernel

private theorem pivotGroup046_leaf03 : FlatLead.scan pivotCheck 44400 80 = true := by
  decide +kernel

private theorem pivotGroup046_leaf04 : FlatLead.scan pivotCheck 44480 80 = true := by
  decide +kernel

private theorem pivotGroup046_leaf05 : FlatLead.scan pivotCheck 44560 80 = true := by
  decide +kernel

private theorem pivotGroup046_leaf06 : FlatLead.scan pivotCheck 44640 80 = true := by
  decide +kernel

private theorem pivotGroup046_leaf07 : FlatLead.scan pivotCheck 44720 80 = true := by
  decide +kernel

private theorem pivotGroup046_leaf08 : FlatLead.scan pivotCheck 44800 80 = true := by
  decide +kernel

private theorem pivotGroup046_leaf09 : FlatLead.scan pivotCheck 44880 80 = true := by
  decide +kernel

private theorem pivotGroup046_leaf10 : FlatLead.scan pivotCheck 44960 80 = true := by
  decide +kernel

private theorem pivotGroup046_leaf11 : FlatLead.scan pivotCheck 45040 80 = true := by
  decide +kernel

theorem pivotGroup046 : FlatLead.scan pivotCheck 44160 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 44160) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 44160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 44160) (left := 80) (right := 160)
    pivotGroup046_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 44240) (left := 80) (right := 80)
    pivotGroup046_leaf01 pivotGroup046_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 44400) (left := 80) (right := 160)
    pivotGroup046_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 44480) (left := 80) (right := 80)
    pivotGroup046_leaf04 pivotGroup046_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 44640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 44640) (left := 80) (right := 160)
    pivotGroup046_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 44720) (left := 80) (right := 80)
    pivotGroup046_leaf07 pivotGroup046_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 44880) (left := 80) (right := 160)
    pivotGroup046_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 44960) (left := 80) (right := 80)
    pivotGroup046_leaf10 pivotGroup046_leaf11))))

end Elkies28.FinalProof
