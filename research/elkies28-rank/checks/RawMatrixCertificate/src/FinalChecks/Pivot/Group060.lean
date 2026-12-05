import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup060_leaf00 : FlatLead.scan pivotCheck 57600 80 = true := by
  decide +kernel

private theorem pivotGroup060_leaf01 : FlatLead.scan pivotCheck 57680 80 = true := by
  decide +kernel

private theorem pivotGroup060_leaf02 : FlatLead.scan pivotCheck 57760 80 = true := by
  decide +kernel

private theorem pivotGroup060_leaf03 : FlatLead.scan pivotCheck 57840 80 = true := by
  decide +kernel

private theorem pivotGroup060_leaf04 : FlatLead.scan pivotCheck 57920 80 = true := by
  decide +kernel

private theorem pivotGroup060_leaf05 : FlatLead.scan pivotCheck 58000 80 = true := by
  decide +kernel

private theorem pivotGroup060_leaf06 : FlatLead.scan pivotCheck 58080 80 = true := by
  decide +kernel

private theorem pivotGroup060_leaf07 : FlatLead.scan pivotCheck 58160 80 = true := by
  decide +kernel

private theorem pivotGroup060_leaf08 : FlatLead.scan pivotCheck 58240 80 = true := by
  decide +kernel

private theorem pivotGroup060_leaf09 : FlatLead.scan pivotCheck 58320 80 = true := by
  decide +kernel

private theorem pivotGroup060_leaf10 : FlatLead.scan pivotCheck 58400 80 = true := by
  decide +kernel

private theorem pivotGroup060_leaf11 : FlatLead.scan pivotCheck 58480 80 = true := by
  decide +kernel

theorem pivotGroup060 : FlatLead.scan pivotCheck 57600 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 57600) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 57600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 57600) (left := 80) (right := 160)
    pivotGroup060_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 57680) (left := 80) (right := 80)
    pivotGroup060_leaf01 pivotGroup060_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 57840) (left := 80) (right := 160)
    pivotGroup060_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 57920) (left := 80) (right := 80)
    pivotGroup060_leaf04 pivotGroup060_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 58080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 58080) (left := 80) (right := 160)
    pivotGroup060_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 58160) (left := 80) (right := 80)
    pivotGroup060_leaf07 pivotGroup060_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 58320) (left := 80) (right := 160)
    pivotGroup060_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 58400) (left := 80) (right := 80)
    pivotGroup060_leaf10 pivotGroup060_leaf11))))

end Elkies28.FinalProof
