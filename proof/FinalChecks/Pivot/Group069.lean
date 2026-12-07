import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup069_leaf00 : FlatLead.scan pivotCheck 66240 80 = true := by
  decide +kernel

private theorem pivotGroup069_leaf01 : FlatLead.scan pivotCheck 66320 80 = true := by
  decide +kernel

private theorem pivotGroup069_leaf02 : FlatLead.scan pivotCheck 66400 80 = true := by
  decide +kernel

private theorem pivotGroup069_leaf03 : FlatLead.scan pivotCheck 66480 80 = true := by
  decide +kernel

private theorem pivotGroup069_leaf04 : FlatLead.scan pivotCheck 66560 80 = true := by
  decide +kernel

private theorem pivotGroup069_leaf05 : FlatLead.scan pivotCheck 66640 80 = true := by
  decide +kernel

private theorem pivotGroup069_leaf06 : FlatLead.scan pivotCheck 66720 80 = true := by
  decide +kernel

private theorem pivotGroup069_leaf07 : FlatLead.scan pivotCheck 66800 80 = true := by
  decide +kernel

private theorem pivotGroup069_leaf08 : FlatLead.scan pivotCheck 66880 80 = true := by
  decide +kernel

private theorem pivotGroup069_leaf09 : FlatLead.scan pivotCheck 66960 80 = true := by
  decide +kernel

private theorem pivotGroup069_leaf10 : FlatLead.scan pivotCheck 67040 80 = true := by
  decide +kernel

private theorem pivotGroup069_leaf11 : FlatLead.scan pivotCheck 67120 80 = true := by
  decide +kernel

theorem pivotGroup069 : FlatLead.scan pivotCheck 66240 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 66240) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 66240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 66240) (left := 80) (right := 160)
    pivotGroup069_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 66320) (left := 80) (right := 80)
    pivotGroup069_leaf01 pivotGroup069_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 66480) (left := 80) (right := 160)
    pivotGroup069_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 66560) (left := 80) (right := 80)
    pivotGroup069_leaf04 pivotGroup069_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 66720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 66720) (left := 80) (right := 160)
    pivotGroup069_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 66800) (left := 80) (right := 80)
    pivotGroup069_leaf07 pivotGroup069_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 66960) (left := 80) (right := 160)
    pivotGroup069_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 67040) (left := 80) (right := 80)
    pivotGroup069_leaf10 pivotGroup069_leaf11))))

end Elkies28.FinalProof
