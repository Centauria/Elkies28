import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup052_leaf00 : FlatLead.scan pivotCheck 49920 80 = true := by
  decide +kernel

private theorem pivotGroup052_leaf01 : FlatLead.scan pivotCheck 50000 80 = true := by
  decide +kernel

private theorem pivotGroup052_leaf02 : FlatLead.scan pivotCheck 50080 80 = true := by
  decide +kernel

private theorem pivotGroup052_leaf03 : FlatLead.scan pivotCheck 50160 80 = true := by
  decide +kernel

private theorem pivotGroup052_leaf04 : FlatLead.scan pivotCheck 50240 80 = true := by
  decide +kernel

private theorem pivotGroup052_leaf05 : FlatLead.scan pivotCheck 50320 80 = true := by
  decide +kernel

private theorem pivotGroup052_leaf06 : FlatLead.scan pivotCheck 50400 80 = true := by
  decide +kernel

private theorem pivotGroup052_leaf07 : FlatLead.scan pivotCheck 50480 80 = true := by
  decide +kernel

private theorem pivotGroup052_leaf08 : FlatLead.scan pivotCheck 50560 80 = true := by
  decide +kernel

private theorem pivotGroup052_leaf09 : FlatLead.scan pivotCheck 50640 80 = true := by
  decide +kernel

private theorem pivotGroup052_leaf10 : FlatLead.scan pivotCheck 50720 80 = true := by
  decide +kernel

private theorem pivotGroup052_leaf11 : FlatLead.scan pivotCheck 50800 80 = true := by
  decide +kernel

theorem pivotGroup052 : FlatLead.scan pivotCheck 49920 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 49920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 49920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 49920) (left := 80) (right := 160)
    pivotGroup052_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 50000) (left := 80) (right := 80)
    pivotGroup052_leaf01 pivotGroup052_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 50160) (left := 80) (right := 160)
    pivotGroup052_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 50240) (left := 80) (right := 80)
    pivotGroup052_leaf04 pivotGroup052_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 50400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 50400) (left := 80) (right := 160)
    pivotGroup052_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 50480) (left := 80) (right := 80)
    pivotGroup052_leaf07 pivotGroup052_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 50640) (left := 80) (right := 160)
    pivotGroup052_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 50720) (left := 80) (right := 80)
    pivotGroup052_leaf10 pivotGroup052_leaf11))))

end Elkies28.FinalProof
