import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup076_leaf00 : FlatLead.scan pivotCheck 72960 80 = true := by
  decide +kernel

private theorem pivotGroup076_leaf01 : FlatLead.scan pivotCheck 73040 80 = true := by
  decide +kernel

private theorem pivotGroup076_leaf02 : FlatLead.scan pivotCheck 73120 80 = true := by
  decide +kernel

private theorem pivotGroup076_leaf03 : FlatLead.scan pivotCheck 73200 80 = true := by
  decide +kernel

private theorem pivotGroup076_leaf04 : FlatLead.scan pivotCheck 73280 80 = true := by
  decide +kernel

private theorem pivotGroup076_leaf05 : FlatLead.scan pivotCheck 73360 80 = true := by
  decide +kernel

private theorem pivotGroup076_leaf06 : FlatLead.scan pivotCheck 73440 80 = true := by
  decide +kernel

private theorem pivotGroup076_leaf07 : FlatLead.scan pivotCheck 73520 80 = true := by
  decide +kernel

private theorem pivotGroup076_leaf08 : FlatLead.scan pivotCheck 73600 80 = true := by
  decide +kernel

private theorem pivotGroup076_leaf09 : FlatLead.scan pivotCheck 73680 80 = true := by
  decide +kernel

private theorem pivotGroup076_leaf10 : FlatLead.scan pivotCheck 73760 80 = true := by
  decide +kernel

private theorem pivotGroup076_leaf11 : FlatLead.scan pivotCheck 73840 80 = true := by
  decide +kernel

theorem pivotGroup076 : FlatLead.scan pivotCheck 72960 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 72960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 72960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 72960) (left := 80) (right := 160)
    pivotGroup076_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 73040) (left := 80) (right := 80)
    pivotGroup076_leaf01 pivotGroup076_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 73200) (left := 80) (right := 160)
    pivotGroup076_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 73280) (left := 80) (right := 80)
    pivotGroup076_leaf04 pivotGroup076_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 73440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 73440) (left := 80) (right := 160)
    pivotGroup076_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 73520) (left := 80) (right := 80)
    pivotGroup076_leaf07 pivotGroup076_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 73680) (left := 80) (right := 160)
    pivotGroup076_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 73760) (left := 80) (right := 80)
    pivotGroup076_leaf10 pivotGroup076_leaf11))))

end Elkies28.FinalProof
