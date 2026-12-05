import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup084_leaf00 : FlatLead.scan pivotCheck 80640 80 = true := by
  decide +kernel

private theorem pivotGroup084_leaf01 : FlatLead.scan pivotCheck 80720 80 = true := by
  decide +kernel

private theorem pivotGroup084_leaf02 : FlatLead.scan pivotCheck 80800 80 = true := by
  decide +kernel

private theorem pivotGroup084_leaf03 : FlatLead.scan pivotCheck 80880 80 = true := by
  decide +kernel

private theorem pivotGroup084_leaf04 : FlatLead.scan pivotCheck 80960 80 = true := by
  decide +kernel

private theorem pivotGroup084_leaf05 : FlatLead.scan pivotCheck 81040 80 = true := by
  decide +kernel

private theorem pivotGroup084_leaf06 : FlatLead.scan pivotCheck 81120 80 = true := by
  decide +kernel

private theorem pivotGroup084_leaf07 : FlatLead.scan pivotCheck 81200 80 = true := by
  decide +kernel

private theorem pivotGroup084_leaf08 : FlatLead.scan pivotCheck 81280 80 = true := by
  decide +kernel

private theorem pivotGroup084_leaf09 : FlatLead.scan pivotCheck 81360 80 = true := by
  decide +kernel

private theorem pivotGroup084_leaf10 : FlatLead.scan pivotCheck 81440 80 = true := by
  decide +kernel

private theorem pivotGroup084_leaf11 : FlatLead.scan pivotCheck 81520 80 = true := by
  decide +kernel

theorem pivotGroup084 : FlatLead.scan pivotCheck 80640 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 80640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 80640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 80640) (left := 80) (right := 160)
    pivotGroup084_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 80720) (left := 80) (right := 80)
    pivotGroup084_leaf01 pivotGroup084_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 80880) (left := 80) (right := 160)
    pivotGroup084_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 80960) (left := 80) (right := 80)
    pivotGroup084_leaf04 pivotGroup084_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 81120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 81120) (left := 80) (right := 160)
    pivotGroup084_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 81200) (left := 80) (right := 80)
    pivotGroup084_leaf07 pivotGroup084_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 81360) (left := 80) (right := 160)
    pivotGroup084_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 81440) (left := 80) (right := 80)
    pivotGroup084_leaf10 pivotGroup084_leaf11))))

end Elkies28.FinalProof
