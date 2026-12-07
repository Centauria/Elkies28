import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup066_leaf00 : FlatLead.scan pivotCheck 63360 80 = true := by
  decide +kernel

private theorem pivotGroup066_leaf01 : FlatLead.scan pivotCheck 63440 80 = true := by
  decide +kernel

private theorem pivotGroup066_leaf02 : FlatLead.scan pivotCheck 63520 80 = true := by
  decide +kernel

private theorem pivotGroup066_leaf03 : FlatLead.scan pivotCheck 63600 80 = true := by
  decide +kernel

private theorem pivotGroup066_leaf04 : FlatLead.scan pivotCheck 63680 80 = true := by
  decide +kernel

private theorem pivotGroup066_leaf05 : FlatLead.scan pivotCheck 63760 80 = true := by
  decide +kernel

private theorem pivotGroup066_leaf06 : FlatLead.scan pivotCheck 63840 80 = true := by
  decide +kernel

private theorem pivotGroup066_leaf07 : FlatLead.scan pivotCheck 63920 80 = true := by
  decide +kernel

private theorem pivotGroup066_leaf08 : FlatLead.scan pivotCheck 64000 80 = true := by
  decide +kernel

private theorem pivotGroup066_leaf09 : FlatLead.scan pivotCheck 64080 80 = true := by
  decide +kernel

private theorem pivotGroup066_leaf10 : FlatLead.scan pivotCheck 64160 80 = true := by
  decide +kernel

private theorem pivotGroup066_leaf11 : FlatLead.scan pivotCheck 64240 80 = true := by
  decide +kernel

theorem pivotGroup066 : FlatLead.scan pivotCheck 63360 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 63360) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 63360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 63360) (left := 80) (right := 160)
    pivotGroup066_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 63440) (left := 80) (right := 80)
    pivotGroup066_leaf01 pivotGroup066_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 63600) (left := 80) (right := 160)
    pivotGroup066_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 63680) (left := 80) (right := 80)
    pivotGroup066_leaf04 pivotGroup066_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 63840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 63840) (left := 80) (right := 160)
    pivotGroup066_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 63920) (left := 80) (right := 80)
    pivotGroup066_leaf07 pivotGroup066_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 64080) (left := 80) (right := 160)
    pivotGroup066_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 64160) (left := 80) (right := 80)
    pivotGroup066_leaf10 pivotGroup066_leaf11))))

end Elkies28.FinalProof
