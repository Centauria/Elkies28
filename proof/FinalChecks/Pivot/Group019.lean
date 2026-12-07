import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup019_leaf00 : FlatLead.scan pivotCheck 18240 80 = true := by
  decide +kernel

private theorem pivotGroup019_leaf01 : FlatLead.scan pivotCheck 18320 80 = true := by
  decide +kernel

private theorem pivotGroup019_leaf02 : FlatLead.scan pivotCheck 18400 80 = true := by
  decide +kernel

private theorem pivotGroup019_leaf03 : FlatLead.scan pivotCheck 18480 80 = true := by
  decide +kernel

private theorem pivotGroup019_leaf04 : FlatLead.scan pivotCheck 18560 80 = true := by
  decide +kernel

private theorem pivotGroup019_leaf05 : FlatLead.scan pivotCheck 18640 80 = true := by
  decide +kernel

private theorem pivotGroup019_leaf06 : FlatLead.scan pivotCheck 18720 80 = true := by
  decide +kernel

private theorem pivotGroup019_leaf07 : FlatLead.scan pivotCheck 18800 80 = true := by
  decide +kernel

private theorem pivotGroup019_leaf08 : FlatLead.scan pivotCheck 18880 80 = true := by
  decide +kernel

private theorem pivotGroup019_leaf09 : FlatLead.scan pivotCheck 18960 80 = true := by
  decide +kernel

private theorem pivotGroup019_leaf10 : FlatLead.scan pivotCheck 19040 80 = true := by
  decide +kernel

private theorem pivotGroup019_leaf11 : FlatLead.scan pivotCheck 19120 80 = true := by
  decide +kernel

theorem pivotGroup019 : FlatLead.scan pivotCheck 18240 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 18240) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 18240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 18240) (left := 80) (right := 160)
    pivotGroup019_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 18320) (left := 80) (right := 80)
    pivotGroup019_leaf01 pivotGroup019_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 18480) (left := 80) (right := 160)
    pivotGroup019_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 18560) (left := 80) (right := 80)
    pivotGroup019_leaf04 pivotGroup019_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 18720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 18720) (left := 80) (right := 160)
    pivotGroup019_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 18800) (left := 80) (right := 80)
    pivotGroup019_leaf07 pivotGroup019_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 18960) (left := 80) (right := 160)
    pivotGroup019_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 19040) (left := 80) (right := 80)
    pivotGroup019_leaf10 pivotGroup019_leaf11))))

end Elkies28.FinalProof
