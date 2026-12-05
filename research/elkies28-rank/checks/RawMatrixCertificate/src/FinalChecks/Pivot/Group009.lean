import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup009_leaf00 : FlatLead.scan pivotCheck 8640 80 = true := by
  decide +kernel

private theorem pivotGroup009_leaf01 : FlatLead.scan pivotCheck 8720 80 = true := by
  decide +kernel

private theorem pivotGroup009_leaf02 : FlatLead.scan pivotCheck 8800 80 = true := by
  decide +kernel

private theorem pivotGroup009_leaf03 : FlatLead.scan pivotCheck 8880 80 = true := by
  decide +kernel

private theorem pivotGroup009_leaf04 : FlatLead.scan pivotCheck 8960 80 = true := by
  decide +kernel

private theorem pivotGroup009_leaf05 : FlatLead.scan pivotCheck 9040 80 = true := by
  decide +kernel

private theorem pivotGroup009_leaf06 : FlatLead.scan pivotCheck 9120 80 = true := by
  decide +kernel

private theorem pivotGroup009_leaf07 : FlatLead.scan pivotCheck 9200 80 = true := by
  decide +kernel

private theorem pivotGroup009_leaf08 : FlatLead.scan pivotCheck 9280 80 = true := by
  decide +kernel

private theorem pivotGroup009_leaf09 : FlatLead.scan pivotCheck 9360 80 = true := by
  decide +kernel

private theorem pivotGroup009_leaf10 : FlatLead.scan pivotCheck 9440 80 = true := by
  decide +kernel

private theorem pivotGroup009_leaf11 : FlatLead.scan pivotCheck 9520 80 = true := by
  decide +kernel

theorem pivotGroup009 : FlatLead.scan pivotCheck 8640 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 8640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 8640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 8640) (left := 80) (right := 160)
    pivotGroup009_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 8720) (left := 80) (right := 80)
    pivotGroup009_leaf01 pivotGroup009_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 8880) (left := 80) (right := 160)
    pivotGroup009_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 8960) (left := 80) (right := 80)
    pivotGroup009_leaf04 pivotGroup009_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 9120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 9120) (left := 80) (right := 160)
    pivotGroup009_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 9200) (left := 80) (right := 80)
    pivotGroup009_leaf07 pivotGroup009_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 9360) (left := 80) (right := 160)
    pivotGroup009_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 9440) (left := 80) (right := 80)
    pivotGroup009_leaf10 pivotGroup009_leaf11))))

end Elkies28.FinalProof
