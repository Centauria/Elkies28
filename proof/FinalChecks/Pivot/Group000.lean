import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup000_leaf00 : FlatLead.scan pivotCheck 0 80 = true := by
  decide +kernel

private theorem pivotGroup000_leaf01 : FlatLead.scan pivotCheck 80 80 = true := by
  decide +kernel

private theorem pivotGroup000_leaf02 : FlatLead.scan pivotCheck 160 80 = true := by
  decide +kernel

private theorem pivotGroup000_leaf03 : FlatLead.scan pivotCheck 240 80 = true := by
  decide +kernel

private theorem pivotGroup000_leaf04 : FlatLead.scan pivotCheck 320 80 = true := by
  decide +kernel

private theorem pivotGroup000_leaf05 : FlatLead.scan pivotCheck 400 80 = true := by
  decide +kernel

private theorem pivotGroup000_leaf06 : FlatLead.scan pivotCheck 480 80 = true := by
  decide +kernel

private theorem pivotGroup000_leaf07 : FlatLead.scan pivotCheck 560 80 = true := by
  decide +kernel

private theorem pivotGroup000_leaf08 : FlatLead.scan pivotCheck 640 80 = true := by
  decide +kernel

private theorem pivotGroup000_leaf09 : FlatLead.scan pivotCheck 720 80 = true := by
  decide +kernel

private theorem pivotGroup000_leaf10 : FlatLead.scan pivotCheck 800 80 = true := by
  decide +kernel

private theorem pivotGroup000_leaf11 : FlatLead.scan pivotCheck 880 80 = true := by
  decide +kernel

theorem pivotGroup000 : FlatLead.scan pivotCheck 0 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 0) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 0) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 0) (left := 80) (right := 160)
    pivotGroup000_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 80) (left := 80) (right := 80)
    pivotGroup000_leaf01 pivotGroup000_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 240) (left := 80) (right := 160)
    pivotGroup000_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 320) (left := 80) (right := 80)
    pivotGroup000_leaf04 pivotGroup000_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 480) (left := 80) (right := 160)
    pivotGroup000_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 560) (left := 80) (right := 80)
    pivotGroup000_leaf07 pivotGroup000_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 720) (left := 80) (right := 160)
    pivotGroup000_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 800) (left := 80) (right := 80)
    pivotGroup000_leaf10 pivotGroup000_leaf11))))

end Elkies28.FinalProof
