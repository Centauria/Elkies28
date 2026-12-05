import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup047_leaf00 : FlatLead.scan pivotCheck 45120 80 = true := by
  decide +kernel

private theorem pivotGroup047_leaf01 : FlatLead.scan pivotCheck 45200 80 = true := by
  decide +kernel

private theorem pivotGroup047_leaf02 : FlatLead.scan pivotCheck 45280 80 = true := by
  decide +kernel

private theorem pivotGroup047_leaf03 : FlatLead.scan pivotCheck 45360 80 = true := by
  decide +kernel

private theorem pivotGroup047_leaf04 : FlatLead.scan pivotCheck 45440 80 = true := by
  decide +kernel

private theorem pivotGroup047_leaf05 : FlatLead.scan pivotCheck 45520 80 = true := by
  decide +kernel

private theorem pivotGroup047_leaf06 : FlatLead.scan pivotCheck 45600 80 = true := by
  decide +kernel

private theorem pivotGroup047_leaf07 : FlatLead.scan pivotCheck 45680 80 = true := by
  decide +kernel

private theorem pivotGroup047_leaf08 : FlatLead.scan pivotCheck 45760 80 = true := by
  decide +kernel

private theorem pivotGroup047_leaf09 : FlatLead.scan pivotCheck 45840 80 = true := by
  decide +kernel

private theorem pivotGroup047_leaf10 : FlatLead.scan pivotCheck 45920 80 = true := by
  decide +kernel

private theorem pivotGroup047_leaf11 : FlatLead.scan pivotCheck 46000 80 = true := by
  decide +kernel

theorem pivotGroup047 : FlatLead.scan pivotCheck 45120 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 45120) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 45120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 45120) (left := 80) (right := 160)
    pivotGroup047_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 45200) (left := 80) (right := 80)
    pivotGroup047_leaf01 pivotGroup047_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 45360) (left := 80) (right := 160)
    pivotGroup047_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 45440) (left := 80) (right := 80)
    pivotGroup047_leaf04 pivotGroup047_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 45600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 45600) (left := 80) (right := 160)
    pivotGroup047_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 45680) (left := 80) (right := 80)
    pivotGroup047_leaf07 pivotGroup047_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 45840) (left := 80) (right := 160)
    pivotGroup047_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 45920) (left := 80) (right := 80)
    pivotGroup047_leaf10 pivotGroup047_leaf11))))

end Elkies28.FinalProof
