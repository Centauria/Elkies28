import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup068_leaf00 : FlatLead.scan pivotCheck 65280 80 = true := by
  decide +kernel

private theorem pivotGroup068_leaf01 : FlatLead.scan pivotCheck 65360 80 = true := by
  decide +kernel

private theorem pivotGroup068_leaf02 : FlatLead.scan pivotCheck 65440 80 = true := by
  decide +kernel

private theorem pivotGroup068_leaf03 : FlatLead.scan pivotCheck 65520 80 = true := by
  decide +kernel

private theorem pivotGroup068_leaf04 : FlatLead.scan pivotCheck 65600 80 = true := by
  decide +kernel

private theorem pivotGroup068_leaf05 : FlatLead.scan pivotCheck 65680 80 = true := by
  decide +kernel

private theorem pivotGroup068_leaf06 : FlatLead.scan pivotCheck 65760 80 = true := by
  decide +kernel

private theorem pivotGroup068_leaf07 : FlatLead.scan pivotCheck 65840 80 = true := by
  decide +kernel

private theorem pivotGroup068_leaf08 : FlatLead.scan pivotCheck 65920 80 = true := by
  decide +kernel

private theorem pivotGroup068_leaf09 : FlatLead.scan pivotCheck 66000 80 = true := by
  decide +kernel

private theorem pivotGroup068_leaf10 : FlatLead.scan pivotCheck 66080 80 = true := by
  decide +kernel

private theorem pivotGroup068_leaf11 : FlatLead.scan pivotCheck 66160 80 = true := by
  decide +kernel

theorem pivotGroup068 : FlatLead.scan pivotCheck 65280 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 65280) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 65280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 65280) (left := 80) (right := 160)
    pivotGroup068_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 65360) (left := 80) (right := 80)
    pivotGroup068_leaf01 pivotGroup068_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 65520) (left := 80) (right := 160)
    pivotGroup068_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 65600) (left := 80) (right := 80)
    pivotGroup068_leaf04 pivotGroup068_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 65760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 65760) (left := 80) (right := 160)
    pivotGroup068_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 65840) (left := 80) (right := 80)
    pivotGroup068_leaf07 pivotGroup068_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 66000) (left := 80) (right := 160)
    pivotGroup068_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 66080) (left := 80) (right := 80)
    pivotGroup068_leaf10 pivotGroup068_leaf11))))

end Elkies28.FinalProof
