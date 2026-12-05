import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup085_leaf00 : FlatLead.scan pivotCheck 81600 80 = true := by
  decide +kernel

private theorem pivotGroup085_leaf01 : FlatLead.scan pivotCheck 81680 80 = true := by
  decide +kernel

private theorem pivotGroup085_leaf02 : FlatLead.scan pivotCheck 81760 80 = true := by
  decide +kernel

private theorem pivotGroup085_leaf03 : FlatLead.scan pivotCheck 81840 80 = true := by
  decide +kernel

private theorem pivotGroup085_leaf04 : FlatLead.scan pivotCheck 81920 80 = true := by
  decide +kernel

private theorem pivotGroup085_leaf05 : FlatLead.scan pivotCheck 82000 80 = true := by
  decide +kernel

private theorem pivotGroup085_leaf06 : FlatLead.scan pivotCheck 82080 80 = true := by
  decide +kernel

private theorem pivotGroup085_leaf07 : FlatLead.scan pivotCheck 82160 80 = true := by
  decide +kernel

private theorem pivotGroup085_leaf08 : FlatLead.scan pivotCheck 82240 80 = true := by
  decide +kernel

private theorem pivotGroup085_leaf09 : FlatLead.scan pivotCheck 82320 80 = true := by
  decide +kernel

private theorem pivotGroup085_leaf10 : FlatLead.scan pivotCheck 82400 80 = true := by
  decide +kernel

private theorem pivotGroup085_leaf11 : FlatLead.scan pivotCheck 82480 80 = true := by
  decide +kernel

theorem pivotGroup085 : FlatLead.scan pivotCheck 81600 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 81600) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 81600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 81600) (left := 80) (right := 160)
    pivotGroup085_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 81680) (left := 80) (right := 80)
    pivotGroup085_leaf01 pivotGroup085_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 81840) (left := 80) (right := 160)
    pivotGroup085_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 81920) (left := 80) (right := 80)
    pivotGroup085_leaf04 pivotGroup085_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 82080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 82080) (left := 80) (right := 160)
    pivotGroup085_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 82160) (left := 80) (right := 80)
    pivotGroup085_leaf07 pivotGroup085_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 82320) (left := 80) (right := 160)
    pivotGroup085_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 82400) (left := 80) (right := 80)
    pivotGroup085_leaf10 pivotGroup085_leaf11))))

end Elkies28.FinalProof
