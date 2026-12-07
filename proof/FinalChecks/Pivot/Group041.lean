import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup041_leaf00 : FlatLead.scan pivotCheck 39360 80 = true := by
  decide +kernel

private theorem pivotGroup041_leaf01 : FlatLead.scan pivotCheck 39440 80 = true := by
  decide +kernel

private theorem pivotGroup041_leaf02 : FlatLead.scan pivotCheck 39520 80 = true := by
  decide +kernel

private theorem pivotGroup041_leaf03 : FlatLead.scan pivotCheck 39600 80 = true := by
  decide +kernel

private theorem pivotGroup041_leaf04 : FlatLead.scan pivotCheck 39680 80 = true := by
  decide +kernel

private theorem pivotGroup041_leaf05 : FlatLead.scan pivotCheck 39760 80 = true := by
  decide +kernel

private theorem pivotGroup041_leaf06 : FlatLead.scan pivotCheck 39840 80 = true := by
  decide +kernel

private theorem pivotGroup041_leaf07 : FlatLead.scan pivotCheck 39920 80 = true := by
  decide +kernel

private theorem pivotGroup041_leaf08 : FlatLead.scan pivotCheck 40000 80 = true := by
  decide +kernel

private theorem pivotGroup041_leaf09 : FlatLead.scan pivotCheck 40080 80 = true := by
  decide +kernel

private theorem pivotGroup041_leaf10 : FlatLead.scan pivotCheck 40160 80 = true := by
  decide +kernel

private theorem pivotGroup041_leaf11 : FlatLead.scan pivotCheck 40240 80 = true := by
  decide +kernel

theorem pivotGroup041 : FlatLead.scan pivotCheck 39360 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 39360) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 39360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 39360) (left := 80) (right := 160)
    pivotGroup041_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 39440) (left := 80) (right := 80)
    pivotGroup041_leaf01 pivotGroup041_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 39600) (left := 80) (right := 160)
    pivotGroup041_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 39680) (left := 80) (right := 80)
    pivotGroup041_leaf04 pivotGroup041_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 39840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 39840) (left := 80) (right := 160)
    pivotGroup041_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 39920) (left := 80) (right := 80)
    pivotGroup041_leaf07 pivotGroup041_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 40080) (left := 80) (right := 160)
    pivotGroup041_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 40160) (left := 80) (right := 80)
    pivotGroup041_leaf10 pivotGroup041_leaf11))))

end Elkies28.FinalProof
