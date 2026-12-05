import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup007_leaf00 : FlatLead.scan pivotCheck 6720 80 = true := by
  decide +kernel

private theorem pivotGroup007_leaf01 : FlatLead.scan pivotCheck 6800 80 = true := by
  decide +kernel

private theorem pivotGroup007_leaf02 : FlatLead.scan pivotCheck 6880 80 = true := by
  decide +kernel

private theorem pivotGroup007_leaf03 : FlatLead.scan pivotCheck 6960 80 = true := by
  decide +kernel

private theorem pivotGroup007_leaf04 : FlatLead.scan pivotCheck 7040 80 = true := by
  decide +kernel

private theorem pivotGroup007_leaf05 : FlatLead.scan pivotCheck 7120 80 = true := by
  decide +kernel

private theorem pivotGroup007_leaf06 : FlatLead.scan pivotCheck 7200 80 = true := by
  decide +kernel

private theorem pivotGroup007_leaf07 : FlatLead.scan pivotCheck 7280 80 = true := by
  decide +kernel

private theorem pivotGroup007_leaf08 : FlatLead.scan pivotCheck 7360 80 = true := by
  decide +kernel

private theorem pivotGroup007_leaf09 : FlatLead.scan pivotCheck 7440 80 = true := by
  decide +kernel

private theorem pivotGroup007_leaf10 : FlatLead.scan pivotCheck 7520 80 = true := by
  decide +kernel

private theorem pivotGroup007_leaf11 : FlatLead.scan pivotCheck 7600 80 = true := by
  decide +kernel

theorem pivotGroup007 : FlatLead.scan pivotCheck 6720 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 6720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 6720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 6720) (left := 80) (right := 160)
    pivotGroup007_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 6800) (left := 80) (right := 80)
    pivotGroup007_leaf01 pivotGroup007_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 6960) (left := 80) (right := 160)
    pivotGroup007_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 7040) (left := 80) (right := 80)
    pivotGroup007_leaf04 pivotGroup007_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 7200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 7200) (left := 80) (right := 160)
    pivotGroup007_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 7280) (left := 80) (right := 80)
    pivotGroup007_leaf07 pivotGroup007_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 7440) (left := 80) (right := 160)
    pivotGroup007_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 7520) (left := 80) (right := 80)
    pivotGroup007_leaf10 pivotGroup007_leaf11))))

end Elkies28.FinalProof
