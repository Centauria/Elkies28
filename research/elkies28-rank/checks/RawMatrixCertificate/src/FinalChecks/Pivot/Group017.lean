import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup017_leaf00 : FlatLead.scan pivotCheck 16320 80 = true := by
  decide +kernel

private theorem pivotGroup017_leaf01 : FlatLead.scan pivotCheck 16400 80 = true := by
  decide +kernel

private theorem pivotGroup017_leaf02 : FlatLead.scan pivotCheck 16480 80 = true := by
  decide +kernel

private theorem pivotGroup017_leaf03 : FlatLead.scan pivotCheck 16560 80 = true := by
  decide +kernel

private theorem pivotGroup017_leaf04 : FlatLead.scan pivotCheck 16640 80 = true := by
  decide +kernel

private theorem pivotGroup017_leaf05 : FlatLead.scan pivotCheck 16720 80 = true := by
  decide +kernel

private theorem pivotGroup017_leaf06 : FlatLead.scan pivotCheck 16800 80 = true := by
  decide +kernel

private theorem pivotGroup017_leaf07 : FlatLead.scan pivotCheck 16880 80 = true := by
  decide +kernel

private theorem pivotGroup017_leaf08 : FlatLead.scan pivotCheck 16960 80 = true := by
  decide +kernel

private theorem pivotGroup017_leaf09 : FlatLead.scan pivotCheck 17040 80 = true := by
  decide +kernel

private theorem pivotGroup017_leaf10 : FlatLead.scan pivotCheck 17120 80 = true := by
  decide +kernel

private theorem pivotGroup017_leaf11 : FlatLead.scan pivotCheck 17200 80 = true := by
  decide +kernel

theorem pivotGroup017 : FlatLead.scan pivotCheck 16320 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 16320) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 16320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 16320) (left := 80) (right := 160)
    pivotGroup017_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 16400) (left := 80) (right := 80)
    pivotGroup017_leaf01 pivotGroup017_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 16560) (left := 80) (right := 160)
    pivotGroup017_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 16640) (left := 80) (right := 80)
    pivotGroup017_leaf04 pivotGroup017_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 16800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 16800) (left := 80) (right := 160)
    pivotGroup017_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 16880) (left := 80) (right := 80)
    pivotGroup017_leaf07 pivotGroup017_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 17040) (left := 80) (right := 160)
    pivotGroup017_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 17120) (left := 80) (right := 80)
    pivotGroup017_leaf10 pivotGroup017_leaf11))))

end Elkies28.FinalProof
