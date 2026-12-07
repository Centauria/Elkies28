import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup018_leaf00 : FlatLead.scan pivotCheck 17280 80 = true := by
  decide +kernel

private theorem pivotGroup018_leaf01 : FlatLead.scan pivotCheck 17360 80 = true := by
  decide +kernel

private theorem pivotGroup018_leaf02 : FlatLead.scan pivotCheck 17440 80 = true := by
  decide +kernel

private theorem pivotGroup018_leaf03 : FlatLead.scan pivotCheck 17520 80 = true := by
  decide +kernel

private theorem pivotGroup018_leaf04 : FlatLead.scan pivotCheck 17600 80 = true := by
  decide +kernel

private theorem pivotGroup018_leaf05 : FlatLead.scan pivotCheck 17680 80 = true := by
  decide +kernel

private theorem pivotGroup018_leaf06 : FlatLead.scan pivotCheck 17760 80 = true := by
  decide +kernel

private theorem pivotGroup018_leaf07 : FlatLead.scan pivotCheck 17840 80 = true := by
  decide +kernel

private theorem pivotGroup018_leaf08 : FlatLead.scan pivotCheck 17920 80 = true := by
  decide +kernel

private theorem pivotGroup018_leaf09 : FlatLead.scan pivotCheck 18000 80 = true := by
  decide +kernel

private theorem pivotGroup018_leaf10 : FlatLead.scan pivotCheck 18080 80 = true := by
  decide +kernel

private theorem pivotGroup018_leaf11 : FlatLead.scan pivotCheck 18160 80 = true := by
  decide +kernel

theorem pivotGroup018 : FlatLead.scan pivotCheck 17280 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 17280) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 17280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 17280) (left := 80) (right := 160)
    pivotGroup018_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 17360) (left := 80) (right := 80)
    pivotGroup018_leaf01 pivotGroup018_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 17520) (left := 80) (right := 160)
    pivotGroup018_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 17600) (left := 80) (right := 80)
    pivotGroup018_leaf04 pivotGroup018_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 17760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 17760) (left := 80) (right := 160)
    pivotGroup018_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 17840) (left := 80) (right := 80)
    pivotGroup018_leaf07 pivotGroup018_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 18000) (left := 80) (right := 160)
    pivotGroup018_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 18080) (left := 80) (right := 80)
    pivotGroup018_leaf10 pivotGroup018_leaf11))))

end Elkies28.FinalProof
