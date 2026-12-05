import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup034_leaf00 : FlatLead.scan pivotCheck 32640 80 = true := by
  decide +kernel

private theorem pivotGroup034_leaf01 : FlatLead.scan pivotCheck 32720 80 = true := by
  decide +kernel

private theorem pivotGroup034_leaf02 : FlatLead.scan pivotCheck 32800 80 = true := by
  decide +kernel

private theorem pivotGroup034_leaf03 : FlatLead.scan pivotCheck 32880 80 = true := by
  decide +kernel

private theorem pivotGroup034_leaf04 : FlatLead.scan pivotCheck 32960 80 = true := by
  decide +kernel

private theorem pivotGroup034_leaf05 : FlatLead.scan pivotCheck 33040 80 = true := by
  decide +kernel

private theorem pivotGroup034_leaf06 : FlatLead.scan pivotCheck 33120 80 = true := by
  decide +kernel

private theorem pivotGroup034_leaf07 : FlatLead.scan pivotCheck 33200 80 = true := by
  decide +kernel

private theorem pivotGroup034_leaf08 : FlatLead.scan pivotCheck 33280 80 = true := by
  decide +kernel

private theorem pivotGroup034_leaf09 : FlatLead.scan pivotCheck 33360 80 = true := by
  decide +kernel

private theorem pivotGroup034_leaf10 : FlatLead.scan pivotCheck 33440 80 = true := by
  decide +kernel

private theorem pivotGroup034_leaf11 : FlatLead.scan pivotCheck 33520 80 = true := by
  decide +kernel

theorem pivotGroup034 : FlatLead.scan pivotCheck 32640 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 32640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 32640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 32640) (left := 80) (right := 160)
    pivotGroup034_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 32720) (left := 80) (right := 80)
    pivotGroup034_leaf01 pivotGroup034_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 32880) (left := 80) (right := 160)
    pivotGroup034_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 32960) (left := 80) (right := 80)
    pivotGroup034_leaf04 pivotGroup034_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 33120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 33120) (left := 80) (right := 160)
    pivotGroup034_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 33200) (left := 80) (right := 80)
    pivotGroup034_leaf07 pivotGroup034_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 33360) (left := 80) (right := 160)
    pivotGroup034_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 33440) (left := 80) (right := 80)
    pivotGroup034_leaf10 pivotGroup034_leaf11))))

end Elkies28.FinalProof
