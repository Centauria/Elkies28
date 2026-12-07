import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup058_leaf00 : FlatLead.scan pivotCheck 55680 80 = true := by
  decide +kernel

private theorem pivotGroup058_leaf01 : FlatLead.scan pivotCheck 55760 80 = true := by
  decide +kernel

private theorem pivotGroup058_leaf02 : FlatLead.scan pivotCheck 55840 80 = true := by
  decide +kernel

private theorem pivotGroup058_leaf03 : FlatLead.scan pivotCheck 55920 80 = true := by
  decide +kernel

private theorem pivotGroup058_leaf04 : FlatLead.scan pivotCheck 56000 80 = true := by
  decide +kernel

private theorem pivotGroup058_leaf05 : FlatLead.scan pivotCheck 56080 80 = true := by
  decide +kernel

private theorem pivotGroup058_leaf06 : FlatLead.scan pivotCheck 56160 80 = true := by
  decide +kernel

private theorem pivotGroup058_leaf07 : FlatLead.scan pivotCheck 56240 80 = true := by
  decide +kernel

private theorem pivotGroup058_leaf08 : FlatLead.scan pivotCheck 56320 80 = true := by
  decide +kernel

private theorem pivotGroup058_leaf09 : FlatLead.scan pivotCheck 56400 80 = true := by
  decide +kernel

private theorem pivotGroup058_leaf10 : FlatLead.scan pivotCheck 56480 80 = true := by
  decide +kernel

private theorem pivotGroup058_leaf11 : FlatLead.scan pivotCheck 56560 80 = true := by
  decide +kernel

theorem pivotGroup058 : FlatLead.scan pivotCheck 55680 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 55680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 55680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 55680) (left := 80) (right := 160)
    pivotGroup058_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 55760) (left := 80) (right := 80)
    pivotGroup058_leaf01 pivotGroup058_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 55920) (left := 80) (right := 160)
    pivotGroup058_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 56000) (left := 80) (right := 80)
    pivotGroup058_leaf04 pivotGroup058_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 56160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 56160) (left := 80) (right := 160)
    pivotGroup058_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 56240) (left := 80) (right := 80)
    pivotGroup058_leaf07 pivotGroup058_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 56400) (left := 80) (right := 160)
    pivotGroup058_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 56480) (left := 80) (right := 80)
    pivotGroup058_leaf10 pivotGroup058_leaf11))))

end Elkies28.FinalProof
