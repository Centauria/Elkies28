import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup035_leaf00 : FlatLead.scan pivotCheck 33600 80 = true := by
  decide +kernel

private theorem pivotGroup035_leaf01 : FlatLead.scan pivotCheck 33680 80 = true := by
  decide +kernel

private theorem pivotGroup035_leaf02 : FlatLead.scan pivotCheck 33760 80 = true := by
  decide +kernel

private theorem pivotGroup035_leaf03 : FlatLead.scan pivotCheck 33840 80 = true := by
  decide +kernel

private theorem pivotGroup035_leaf04 : FlatLead.scan pivotCheck 33920 80 = true := by
  decide +kernel

private theorem pivotGroup035_leaf05 : FlatLead.scan pivotCheck 34000 80 = true := by
  decide +kernel

private theorem pivotGroup035_leaf06 : FlatLead.scan pivotCheck 34080 80 = true := by
  decide +kernel

private theorem pivotGroup035_leaf07 : FlatLead.scan pivotCheck 34160 80 = true := by
  decide +kernel

private theorem pivotGroup035_leaf08 : FlatLead.scan pivotCheck 34240 80 = true := by
  decide +kernel

private theorem pivotGroup035_leaf09 : FlatLead.scan pivotCheck 34320 80 = true := by
  decide +kernel

private theorem pivotGroup035_leaf10 : FlatLead.scan pivotCheck 34400 80 = true := by
  decide +kernel

private theorem pivotGroup035_leaf11 : FlatLead.scan pivotCheck 34480 80 = true := by
  decide +kernel

theorem pivotGroup035 : FlatLead.scan pivotCheck 33600 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 33600) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 33600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 33600) (left := 80) (right := 160)
    pivotGroup035_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 33680) (left := 80) (right := 80)
    pivotGroup035_leaf01 pivotGroup035_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 33840) (left := 80) (right := 160)
    pivotGroup035_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 33920) (left := 80) (right := 80)
    pivotGroup035_leaf04 pivotGroup035_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 34080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 34080) (left := 80) (right := 160)
    pivotGroup035_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 34160) (left := 80) (right := 80)
    pivotGroup035_leaf07 pivotGroup035_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 34320) (left := 80) (right := 160)
    pivotGroup035_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 34400) (left := 80) (right := 80)
    pivotGroup035_leaf10 pivotGroup035_leaf11))))

end Elkies28.FinalProof
