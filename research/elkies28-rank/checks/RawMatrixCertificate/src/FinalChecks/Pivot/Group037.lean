import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup037_leaf00 : FlatLead.scan pivotCheck 35520 80 = true := by
  decide +kernel

private theorem pivotGroup037_leaf01 : FlatLead.scan pivotCheck 35600 80 = true := by
  decide +kernel

private theorem pivotGroup037_leaf02 : FlatLead.scan pivotCheck 35680 80 = true := by
  decide +kernel

private theorem pivotGroup037_leaf03 : FlatLead.scan pivotCheck 35760 80 = true := by
  decide +kernel

private theorem pivotGroup037_leaf04 : FlatLead.scan pivotCheck 35840 80 = true := by
  decide +kernel

private theorem pivotGroup037_leaf05 : FlatLead.scan pivotCheck 35920 80 = true := by
  decide +kernel

private theorem pivotGroup037_leaf06 : FlatLead.scan pivotCheck 36000 80 = true := by
  decide +kernel

private theorem pivotGroup037_leaf07 : FlatLead.scan pivotCheck 36080 80 = true := by
  decide +kernel

private theorem pivotGroup037_leaf08 : FlatLead.scan pivotCheck 36160 80 = true := by
  decide +kernel

private theorem pivotGroup037_leaf09 : FlatLead.scan pivotCheck 36240 80 = true := by
  decide +kernel

private theorem pivotGroup037_leaf10 : FlatLead.scan pivotCheck 36320 80 = true := by
  decide +kernel

private theorem pivotGroup037_leaf11 : FlatLead.scan pivotCheck 36400 80 = true := by
  decide +kernel

theorem pivotGroup037 : FlatLead.scan pivotCheck 35520 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 35520) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 35520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 35520) (left := 80) (right := 160)
    pivotGroup037_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 35600) (left := 80) (right := 80)
    pivotGroup037_leaf01 pivotGroup037_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 35760) (left := 80) (right := 160)
    pivotGroup037_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 35840) (left := 80) (right := 80)
    pivotGroup037_leaf04 pivotGroup037_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 36000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 36000) (left := 80) (right := 160)
    pivotGroup037_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 36080) (left := 80) (right := 80)
    pivotGroup037_leaf07 pivotGroup037_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 36240) (left := 80) (right := 160)
    pivotGroup037_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 36320) (left := 80) (right := 80)
    pivotGroup037_leaf10 pivotGroup037_leaf11))))

end Elkies28.FinalProof
