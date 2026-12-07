import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup023_leaf00 : FlatLead.scan pivotCheck 22080 80 = true := by
  decide +kernel

private theorem pivotGroup023_leaf01 : FlatLead.scan pivotCheck 22160 80 = true := by
  decide +kernel

private theorem pivotGroup023_leaf02 : FlatLead.scan pivotCheck 22240 80 = true := by
  decide +kernel

private theorem pivotGroup023_leaf03 : FlatLead.scan pivotCheck 22320 80 = true := by
  decide +kernel

private theorem pivotGroup023_leaf04 : FlatLead.scan pivotCheck 22400 80 = true := by
  decide +kernel

private theorem pivotGroup023_leaf05 : FlatLead.scan pivotCheck 22480 80 = true := by
  decide +kernel

private theorem pivotGroup023_leaf06 : FlatLead.scan pivotCheck 22560 80 = true := by
  decide +kernel

private theorem pivotGroup023_leaf07 : FlatLead.scan pivotCheck 22640 80 = true := by
  decide +kernel

private theorem pivotGroup023_leaf08 : FlatLead.scan pivotCheck 22720 80 = true := by
  decide +kernel

private theorem pivotGroup023_leaf09 : FlatLead.scan pivotCheck 22800 80 = true := by
  decide +kernel

private theorem pivotGroup023_leaf10 : FlatLead.scan pivotCheck 22880 80 = true := by
  decide +kernel

private theorem pivotGroup023_leaf11 : FlatLead.scan pivotCheck 22960 80 = true := by
  decide +kernel

theorem pivotGroup023 : FlatLead.scan pivotCheck 22080 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 22080) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 22080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 22080) (left := 80) (right := 160)
    pivotGroup023_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 22160) (left := 80) (right := 80)
    pivotGroup023_leaf01 pivotGroup023_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 22320) (left := 80) (right := 160)
    pivotGroup023_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 22400) (left := 80) (right := 80)
    pivotGroup023_leaf04 pivotGroup023_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 22560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 22560) (left := 80) (right := 160)
    pivotGroup023_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 22640) (left := 80) (right := 80)
    pivotGroup023_leaf07 pivotGroup023_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 22800) (left := 80) (right := 160)
    pivotGroup023_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 22880) (left := 80) (right := 80)
    pivotGroup023_leaf10 pivotGroup023_leaf11))))

end Elkies28.FinalProof
