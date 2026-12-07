import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup025_leaf00 : FlatLead.scan pivotCheck 24000 80 = true := by
  decide +kernel

private theorem pivotGroup025_leaf01 : FlatLead.scan pivotCheck 24080 80 = true := by
  decide +kernel

private theorem pivotGroup025_leaf02 : FlatLead.scan pivotCheck 24160 80 = true := by
  decide +kernel

private theorem pivotGroup025_leaf03 : FlatLead.scan pivotCheck 24240 80 = true := by
  decide +kernel

private theorem pivotGroup025_leaf04 : FlatLead.scan pivotCheck 24320 80 = true := by
  decide +kernel

private theorem pivotGroup025_leaf05 : FlatLead.scan pivotCheck 24400 80 = true := by
  decide +kernel

private theorem pivotGroup025_leaf06 : FlatLead.scan pivotCheck 24480 80 = true := by
  decide +kernel

private theorem pivotGroup025_leaf07 : FlatLead.scan pivotCheck 24560 80 = true := by
  decide +kernel

private theorem pivotGroup025_leaf08 : FlatLead.scan pivotCheck 24640 80 = true := by
  decide +kernel

private theorem pivotGroup025_leaf09 : FlatLead.scan pivotCheck 24720 80 = true := by
  decide +kernel

private theorem pivotGroup025_leaf10 : FlatLead.scan pivotCheck 24800 80 = true := by
  decide +kernel

private theorem pivotGroup025_leaf11 : FlatLead.scan pivotCheck 24880 80 = true := by
  decide +kernel

theorem pivotGroup025 : FlatLead.scan pivotCheck 24000 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 24000) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 24000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 24000) (left := 80) (right := 160)
    pivotGroup025_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 24080) (left := 80) (right := 80)
    pivotGroup025_leaf01 pivotGroup025_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 24240) (left := 80) (right := 160)
    pivotGroup025_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 24320) (left := 80) (right := 80)
    pivotGroup025_leaf04 pivotGroup025_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 24480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 24480) (left := 80) (right := 160)
    pivotGroup025_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 24560) (left := 80) (right := 80)
    pivotGroup025_leaf07 pivotGroup025_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 24720) (left := 80) (right := 160)
    pivotGroup025_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 24800) (left := 80) (right := 80)
    pivotGroup025_leaf10 pivotGroup025_leaf11))))

end Elkies28.FinalProof
