import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup078_leaf00 : FlatLead.scan pivotCheck 74880 80 = true := by
  decide +kernel

private theorem pivotGroup078_leaf01 : FlatLead.scan pivotCheck 74960 80 = true := by
  decide +kernel

private theorem pivotGroup078_leaf02 : FlatLead.scan pivotCheck 75040 80 = true := by
  decide +kernel

private theorem pivotGroup078_leaf03 : FlatLead.scan pivotCheck 75120 80 = true := by
  decide +kernel

private theorem pivotGroup078_leaf04 : FlatLead.scan pivotCheck 75200 80 = true := by
  decide +kernel

private theorem pivotGroup078_leaf05 : FlatLead.scan pivotCheck 75280 80 = true := by
  decide +kernel

private theorem pivotGroup078_leaf06 : FlatLead.scan pivotCheck 75360 80 = true := by
  decide +kernel

private theorem pivotGroup078_leaf07 : FlatLead.scan pivotCheck 75440 80 = true := by
  decide +kernel

private theorem pivotGroup078_leaf08 : FlatLead.scan pivotCheck 75520 80 = true := by
  decide +kernel

private theorem pivotGroup078_leaf09 : FlatLead.scan pivotCheck 75600 80 = true := by
  decide +kernel

private theorem pivotGroup078_leaf10 : FlatLead.scan pivotCheck 75680 80 = true := by
  decide +kernel

private theorem pivotGroup078_leaf11 : FlatLead.scan pivotCheck 75760 80 = true := by
  decide +kernel

theorem pivotGroup078 : FlatLead.scan pivotCheck 74880 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 74880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 74880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 74880) (left := 80) (right := 160)
    pivotGroup078_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 74960) (left := 80) (right := 80)
    pivotGroup078_leaf01 pivotGroup078_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 75120) (left := 80) (right := 160)
    pivotGroup078_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 75200) (left := 80) (right := 80)
    pivotGroup078_leaf04 pivotGroup078_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 75360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 75360) (left := 80) (right := 160)
    pivotGroup078_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 75440) (left := 80) (right := 80)
    pivotGroup078_leaf07 pivotGroup078_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 75600) (left := 80) (right := 160)
    pivotGroup078_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 75680) (left := 80) (right := 80)
    pivotGroup078_leaf10 pivotGroup078_leaf11))))

end Elkies28.FinalProof
