import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup003_leaf00 : FlatLead.scan pivotCheck 2880 80 = true := by
  decide +kernel

private theorem pivotGroup003_leaf01 : FlatLead.scan pivotCheck 2960 80 = true := by
  decide +kernel

private theorem pivotGroup003_leaf02 : FlatLead.scan pivotCheck 3040 80 = true := by
  decide +kernel

private theorem pivotGroup003_leaf03 : FlatLead.scan pivotCheck 3120 80 = true := by
  decide +kernel

private theorem pivotGroup003_leaf04 : FlatLead.scan pivotCheck 3200 80 = true := by
  decide +kernel

private theorem pivotGroup003_leaf05 : FlatLead.scan pivotCheck 3280 80 = true := by
  decide +kernel

private theorem pivotGroup003_leaf06 : FlatLead.scan pivotCheck 3360 80 = true := by
  decide +kernel

private theorem pivotGroup003_leaf07 : FlatLead.scan pivotCheck 3440 80 = true := by
  decide +kernel

private theorem pivotGroup003_leaf08 : FlatLead.scan pivotCheck 3520 80 = true := by
  decide +kernel

private theorem pivotGroup003_leaf09 : FlatLead.scan pivotCheck 3600 80 = true := by
  decide +kernel

private theorem pivotGroup003_leaf10 : FlatLead.scan pivotCheck 3680 80 = true := by
  decide +kernel

private theorem pivotGroup003_leaf11 : FlatLead.scan pivotCheck 3760 80 = true := by
  decide +kernel

theorem pivotGroup003 : FlatLead.scan pivotCheck 2880 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 2880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 2880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 2880) (left := 80) (right := 160)
    pivotGroup003_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 2960) (left := 80) (right := 80)
    pivotGroup003_leaf01 pivotGroup003_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 3120) (left := 80) (right := 160)
    pivotGroup003_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 3200) (left := 80) (right := 80)
    pivotGroup003_leaf04 pivotGroup003_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 3360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 3360) (left := 80) (right := 160)
    pivotGroup003_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 3440) (left := 80) (right := 80)
    pivotGroup003_leaf07 pivotGroup003_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 3600) (left := 80) (right := 160)
    pivotGroup003_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 3680) (left := 80) (right := 80)
    pivotGroup003_leaf10 pivotGroup003_leaf11))))

end Elkies28.FinalProof
