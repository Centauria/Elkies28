import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup073_leaf00 : FlatLead.scan pivotCheck 70080 80 = true := by
  decide +kernel

private theorem pivotGroup073_leaf01 : FlatLead.scan pivotCheck 70160 80 = true := by
  decide +kernel

private theorem pivotGroup073_leaf02 : FlatLead.scan pivotCheck 70240 80 = true := by
  decide +kernel

private theorem pivotGroup073_leaf03 : FlatLead.scan pivotCheck 70320 80 = true := by
  decide +kernel

private theorem pivotGroup073_leaf04 : FlatLead.scan pivotCheck 70400 80 = true := by
  decide +kernel

private theorem pivotGroup073_leaf05 : FlatLead.scan pivotCheck 70480 80 = true := by
  decide +kernel

private theorem pivotGroup073_leaf06 : FlatLead.scan pivotCheck 70560 80 = true := by
  decide +kernel

private theorem pivotGroup073_leaf07 : FlatLead.scan pivotCheck 70640 80 = true := by
  decide +kernel

private theorem pivotGroup073_leaf08 : FlatLead.scan pivotCheck 70720 80 = true := by
  decide +kernel

private theorem pivotGroup073_leaf09 : FlatLead.scan pivotCheck 70800 80 = true := by
  decide +kernel

private theorem pivotGroup073_leaf10 : FlatLead.scan pivotCheck 70880 80 = true := by
  decide +kernel

private theorem pivotGroup073_leaf11 : FlatLead.scan pivotCheck 70960 80 = true := by
  decide +kernel

theorem pivotGroup073 : FlatLead.scan pivotCheck 70080 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 70080) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 70080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 70080) (left := 80) (right := 160)
    pivotGroup073_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 70160) (left := 80) (right := 80)
    pivotGroup073_leaf01 pivotGroup073_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 70320) (left := 80) (right := 160)
    pivotGroup073_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 70400) (left := 80) (right := 80)
    pivotGroup073_leaf04 pivotGroup073_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 70560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 70560) (left := 80) (right := 160)
    pivotGroup073_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 70640) (left := 80) (right := 80)
    pivotGroup073_leaf07 pivotGroup073_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 70800) (left := 80) (right := 160)
    pivotGroup073_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 70880) (left := 80) (right := 80)
    pivotGroup073_leaf10 pivotGroup073_leaf11))))

end Elkies28.FinalProof
