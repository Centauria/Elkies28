import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup006_leaf00 : FlatLead.scan pivotCheck 5760 80 = true := by
  decide +kernel

private theorem pivotGroup006_leaf01 : FlatLead.scan pivotCheck 5840 80 = true := by
  decide +kernel

private theorem pivotGroup006_leaf02 : FlatLead.scan pivotCheck 5920 80 = true := by
  decide +kernel

private theorem pivotGroup006_leaf03 : FlatLead.scan pivotCheck 6000 80 = true := by
  decide +kernel

private theorem pivotGroup006_leaf04 : FlatLead.scan pivotCheck 6080 80 = true := by
  decide +kernel

private theorem pivotGroup006_leaf05 : FlatLead.scan pivotCheck 6160 80 = true := by
  decide +kernel

private theorem pivotGroup006_leaf06 : FlatLead.scan pivotCheck 6240 80 = true := by
  decide +kernel

private theorem pivotGroup006_leaf07 : FlatLead.scan pivotCheck 6320 80 = true := by
  decide +kernel

private theorem pivotGroup006_leaf08 : FlatLead.scan pivotCheck 6400 80 = true := by
  decide +kernel

private theorem pivotGroup006_leaf09 : FlatLead.scan pivotCheck 6480 80 = true := by
  decide +kernel

private theorem pivotGroup006_leaf10 : FlatLead.scan pivotCheck 6560 80 = true := by
  decide +kernel

private theorem pivotGroup006_leaf11 : FlatLead.scan pivotCheck 6640 80 = true := by
  decide +kernel

theorem pivotGroup006 : FlatLead.scan pivotCheck 5760 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 5760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 5760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 5760) (left := 80) (right := 160)
    pivotGroup006_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 5840) (left := 80) (right := 80)
    pivotGroup006_leaf01 pivotGroup006_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 6000) (left := 80) (right := 160)
    pivotGroup006_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 6080) (left := 80) (right := 80)
    pivotGroup006_leaf04 pivotGroup006_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 6240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 6240) (left := 80) (right := 160)
    pivotGroup006_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 6320) (left := 80) (right := 80)
    pivotGroup006_leaf07 pivotGroup006_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 6480) (left := 80) (right := 160)
    pivotGroup006_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 6560) (left := 80) (right := 80)
    pivotGroup006_leaf10 pivotGroup006_leaf11))))

end Elkies28.FinalProof
