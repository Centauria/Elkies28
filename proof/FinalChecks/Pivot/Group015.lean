import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup015_leaf00 : FlatLead.scan pivotCheck 14400 80 = true := by
  decide +kernel

private theorem pivotGroup015_leaf01 : FlatLead.scan pivotCheck 14480 80 = true := by
  decide +kernel

private theorem pivotGroup015_leaf02 : FlatLead.scan pivotCheck 14560 80 = true := by
  decide +kernel

private theorem pivotGroup015_leaf03 : FlatLead.scan pivotCheck 14640 80 = true := by
  decide +kernel

private theorem pivotGroup015_leaf04 : FlatLead.scan pivotCheck 14720 80 = true := by
  decide +kernel

private theorem pivotGroup015_leaf05 : FlatLead.scan pivotCheck 14800 80 = true := by
  decide +kernel

private theorem pivotGroup015_leaf06 : FlatLead.scan pivotCheck 14880 80 = true := by
  decide +kernel

private theorem pivotGroup015_leaf07 : FlatLead.scan pivotCheck 14960 80 = true := by
  decide +kernel

private theorem pivotGroup015_leaf08 : FlatLead.scan pivotCheck 15040 80 = true := by
  decide +kernel

private theorem pivotGroup015_leaf09 : FlatLead.scan pivotCheck 15120 80 = true := by
  decide +kernel

private theorem pivotGroup015_leaf10 : FlatLead.scan pivotCheck 15200 80 = true := by
  decide +kernel

private theorem pivotGroup015_leaf11 : FlatLead.scan pivotCheck 15280 80 = true := by
  decide +kernel

theorem pivotGroup015 : FlatLead.scan pivotCheck 14400 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 14400) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 14400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 14400) (left := 80) (right := 160)
    pivotGroup015_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 14480) (left := 80) (right := 80)
    pivotGroup015_leaf01 pivotGroup015_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 14640) (left := 80) (right := 160)
    pivotGroup015_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 14720) (left := 80) (right := 80)
    pivotGroup015_leaf04 pivotGroup015_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 14880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 14880) (left := 80) (right := 160)
    pivotGroup015_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 14960) (left := 80) (right := 80)
    pivotGroup015_leaf07 pivotGroup015_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 15120) (left := 80) (right := 160)
    pivotGroup015_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 15200) (left := 80) (right := 80)
    pivotGroup015_leaf10 pivotGroup015_leaf11))))

end Elkies28.FinalProof
