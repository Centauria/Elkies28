import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup055_leaf00 : FlatLead.scan pivotCheck 52800 80 = true := by
  decide +kernel

private theorem pivotGroup055_leaf01 : FlatLead.scan pivotCheck 52880 80 = true := by
  decide +kernel

private theorem pivotGroup055_leaf02 : FlatLead.scan pivotCheck 52960 80 = true := by
  decide +kernel

private theorem pivotGroup055_leaf03 : FlatLead.scan pivotCheck 53040 80 = true := by
  decide +kernel

private theorem pivotGroup055_leaf04 : FlatLead.scan pivotCheck 53120 80 = true := by
  decide +kernel

private theorem pivotGroup055_leaf05 : FlatLead.scan pivotCheck 53200 80 = true := by
  decide +kernel

private theorem pivotGroup055_leaf06 : FlatLead.scan pivotCheck 53280 80 = true := by
  decide +kernel

private theorem pivotGroup055_leaf07 : FlatLead.scan pivotCheck 53360 80 = true := by
  decide +kernel

private theorem pivotGroup055_leaf08 : FlatLead.scan pivotCheck 53440 80 = true := by
  decide +kernel

private theorem pivotGroup055_leaf09 : FlatLead.scan pivotCheck 53520 80 = true := by
  decide +kernel

private theorem pivotGroup055_leaf10 : FlatLead.scan pivotCheck 53600 80 = true := by
  decide +kernel

private theorem pivotGroup055_leaf11 : FlatLead.scan pivotCheck 53680 80 = true := by
  decide +kernel

theorem pivotGroup055 : FlatLead.scan pivotCheck 52800 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 52800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 52800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 52800) (left := 80) (right := 160)
    pivotGroup055_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 52880) (left := 80) (right := 80)
    pivotGroup055_leaf01 pivotGroup055_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 53040) (left := 80) (right := 160)
    pivotGroup055_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 53120) (left := 80) (right := 80)
    pivotGroup055_leaf04 pivotGroup055_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 53280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 53280) (left := 80) (right := 160)
    pivotGroup055_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 53360) (left := 80) (right := 80)
    pivotGroup055_leaf07 pivotGroup055_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 53520) (left := 80) (right := 160)
    pivotGroup055_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 53600) (left := 80) (right := 80)
    pivotGroup055_leaf10 pivotGroup055_leaf11))))

end Elkies28.FinalProof
