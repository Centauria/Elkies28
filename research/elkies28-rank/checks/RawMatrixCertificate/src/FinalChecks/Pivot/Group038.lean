import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup038_leaf00 : FlatLead.scan pivotCheck 36480 80 = true := by
  decide +kernel

private theorem pivotGroup038_leaf01 : FlatLead.scan pivotCheck 36560 80 = true := by
  decide +kernel

private theorem pivotGroup038_leaf02 : FlatLead.scan pivotCheck 36640 80 = true := by
  decide +kernel

private theorem pivotGroup038_leaf03 : FlatLead.scan pivotCheck 36720 80 = true := by
  decide +kernel

private theorem pivotGroup038_leaf04 : FlatLead.scan pivotCheck 36800 80 = true := by
  decide +kernel

private theorem pivotGroup038_leaf05 : FlatLead.scan pivotCheck 36880 80 = true := by
  decide +kernel

private theorem pivotGroup038_leaf06 : FlatLead.scan pivotCheck 36960 80 = true := by
  decide +kernel

private theorem pivotGroup038_leaf07 : FlatLead.scan pivotCheck 37040 80 = true := by
  decide +kernel

private theorem pivotGroup038_leaf08 : FlatLead.scan pivotCheck 37120 80 = true := by
  decide +kernel

private theorem pivotGroup038_leaf09 : FlatLead.scan pivotCheck 37200 80 = true := by
  decide +kernel

private theorem pivotGroup038_leaf10 : FlatLead.scan pivotCheck 37280 80 = true := by
  decide +kernel

private theorem pivotGroup038_leaf11 : FlatLead.scan pivotCheck 37360 80 = true := by
  decide +kernel

theorem pivotGroup038 : FlatLead.scan pivotCheck 36480 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 36480) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 36480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 36480) (left := 80) (right := 160)
    pivotGroup038_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 36560) (left := 80) (right := 80)
    pivotGroup038_leaf01 pivotGroup038_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 36720) (left := 80) (right := 160)
    pivotGroup038_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 36800) (left := 80) (right := 80)
    pivotGroup038_leaf04 pivotGroup038_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 36960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 36960) (left := 80) (right := 160)
    pivotGroup038_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 37040) (left := 80) (right := 80)
    pivotGroup038_leaf07 pivotGroup038_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 37200) (left := 80) (right := 160)
    pivotGroup038_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 37280) (left := 80) (right := 80)
    pivotGroup038_leaf10 pivotGroup038_leaf11))))

end Elkies28.FinalProof
