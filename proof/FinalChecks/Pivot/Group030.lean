import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup030_leaf00 : FlatLead.scan pivotCheck 28800 80 = true := by
  decide +kernel

private theorem pivotGroup030_leaf01 : FlatLead.scan pivotCheck 28880 80 = true := by
  decide +kernel

private theorem pivotGroup030_leaf02 : FlatLead.scan pivotCheck 28960 80 = true := by
  decide +kernel

private theorem pivotGroup030_leaf03 : FlatLead.scan pivotCheck 29040 80 = true := by
  decide +kernel

private theorem pivotGroup030_leaf04 : FlatLead.scan pivotCheck 29120 80 = true := by
  decide +kernel

private theorem pivotGroup030_leaf05 : FlatLead.scan pivotCheck 29200 80 = true := by
  decide +kernel

private theorem pivotGroup030_leaf06 : FlatLead.scan pivotCheck 29280 80 = true := by
  decide +kernel

private theorem pivotGroup030_leaf07 : FlatLead.scan pivotCheck 29360 80 = true := by
  decide +kernel

private theorem pivotGroup030_leaf08 : FlatLead.scan pivotCheck 29440 80 = true := by
  decide +kernel

private theorem pivotGroup030_leaf09 : FlatLead.scan pivotCheck 29520 80 = true := by
  decide +kernel

private theorem pivotGroup030_leaf10 : FlatLead.scan pivotCheck 29600 80 = true := by
  decide +kernel

private theorem pivotGroup030_leaf11 : FlatLead.scan pivotCheck 29680 80 = true := by
  decide +kernel

theorem pivotGroup030 : FlatLead.scan pivotCheck 28800 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 28800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 28800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 28800) (left := 80) (right := 160)
    pivotGroup030_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 28880) (left := 80) (right := 80)
    pivotGroup030_leaf01 pivotGroup030_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 29040) (left := 80) (right := 160)
    pivotGroup030_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 29120) (left := 80) (right := 80)
    pivotGroup030_leaf04 pivotGroup030_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 29280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 29280) (left := 80) (right := 160)
    pivotGroup030_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 29360) (left := 80) (right := 80)
    pivotGroup030_leaf07 pivotGroup030_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 29520) (left := 80) (right := 160)
    pivotGroup030_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 29600) (left := 80) (right := 80)
    pivotGroup030_leaf10 pivotGroup030_leaf11))))

end Elkies28.FinalProof
