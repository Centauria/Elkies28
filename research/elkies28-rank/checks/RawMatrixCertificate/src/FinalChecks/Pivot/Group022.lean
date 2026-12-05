import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup022_leaf00 : FlatLead.scan pivotCheck 21120 80 = true := by
  decide +kernel

private theorem pivotGroup022_leaf01 : FlatLead.scan pivotCheck 21200 80 = true := by
  decide +kernel

private theorem pivotGroup022_leaf02 : FlatLead.scan pivotCheck 21280 80 = true := by
  decide +kernel

private theorem pivotGroup022_leaf03 : FlatLead.scan pivotCheck 21360 80 = true := by
  decide +kernel

private theorem pivotGroup022_leaf04 : FlatLead.scan pivotCheck 21440 80 = true := by
  decide +kernel

private theorem pivotGroup022_leaf05 : FlatLead.scan pivotCheck 21520 80 = true := by
  decide +kernel

private theorem pivotGroup022_leaf06 : FlatLead.scan pivotCheck 21600 80 = true := by
  decide +kernel

private theorem pivotGroup022_leaf07 : FlatLead.scan pivotCheck 21680 80 = true := by
  decide +kernel

private theorem pivotGroup022_leaf08 : FlatLead.scan pivotCheck 21760 80 = true := by
  decide +kernel

private theorem pivotGroup022_leaf09 : FlatLead.scan pivotCheck 21840 80 = true := by
  decide +kernel

private theorem pivotGroup022_leaf10 : FlatLead.scan pivotCheck 21920 80 = true := by
  decide +kernel

private theorem pivotGroup022_leaf11 : FlatLead.scan pivotCheck 22000 80 = true := by
  decide +kernel

theorem pivotGroup022 : FlatLead.scan pivotCheck 21120 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 21120) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 21120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 21120) (left := 80) (right := 160)
    pivotGroup022_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 21200) (left := 80) (right := 80)
    pivotGroup022_leaf01 pivotGroup022_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 21360) (left := 80) (right := 160)
    pivotGroup022_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 21440) (left := 80) (right := 80)
    pivotGroup022_leaf04 pivotGroup022_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 21600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 21600) (left := 80) (right := 160)
    pivotGroup022_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 21680) (left := 80) (right := 80)
    pivotGroup022_leaf07 pivotGroup022_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 21840) (left := 80) (right := 160)
    pivotGroup022_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 21920) (left := 80) (right := 80)
    pivotGroup022_leaf10 pivotGroup022_leaf11))))

end Elkies28.FinalProof
