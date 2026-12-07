import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup020_leaf00 : FlatLead.scan pivotCheck 19200 80 = true := by
  decide +kernel

private theorem pivotGroup020_leaf01 : FlatLead.scan pivotCheck 19280 80 = true := by
  decide +kernel

private theorem pivotGroup020_leaf02 : FlatLead.scan pivotCheck 19360 80 = true := by
  decide +kernel

private theorem pivotGroup020_leaf03 : FlatLead.scan pivotCheck 19440 80 = true := by
  decide +kernel

private theorem pivotGroup020_leaf04 : FlatLead.scan pivotCheck 19520 80 = true := by
  decide +kernel

private theorem pivotGroup020_leaf05 : FlatLead.scan pivotCheck 19600 80 = true := by
  decide +kernel

private theorem pivotGroup020_leaf06 : FlatLead.scan pivotCheck 19680 80 = true := by
  decide +kernel

private theorem pivotGroup020_leaf07 : FlatLead.scan pivotCheck 19760 80 = true := by
  decide +kernel

private theorem pivotGroup020_leaf08 : FlatLead.scan pivotCheck 19840 80 = true := by
  decide +kernel

private theorem pivotGroup020_leaf09 : FlatLead.scan pivotCheck 19920 80 = true := by
  decide +kernel

private theorem pivotGroup020_leaf10 : FlatLead.scan pivotCheck 20000 80 = true := by
  decide +kernel

private theorem pivotGroup020_leaf11 : FlatLead.scan pivotCheck 20080 80 = true := by
  decide +kernel

theorem pivotGroup020 : FlatLead.scan pivotCheck 19200 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 19200) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 19200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 19200) (left := 80) (right := 160)
    pivotGroup020_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 19280) (left := 80) (right := 80)
    pivotGroup020_leaf01 pivotGroup020_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 19440) (left := 80) (right := 160)
    pivotGroup020_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 19520) (left := 80) (right := 80)
    pivotGroup020_leaf04 pivotGroup020_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 19680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 19680) (left := 80) (right := 160)
    pivotGroup020_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 19760) (left := 80) (right := 80)
    pivotGroup020_leaf07 pivotGroup020_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 19920) (left := 80) (right := 160)
    pivotGroup020_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 20000) (left := 80) (right := 80)
    pivotGroup020_leaf10 pivotGroup020_leaf11))))

end Elkies28.FinalProof
