import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup013_leaf00 : FlatLead.scan pivotCheck 12480 80 = true := by
  decide +kernel

private theorem pivotGroup013_leaf01 : FlatLead.scan pivotCheck 12560 80 = true := by
  decide +kernel

private theorem pivotGroup013_leaf02 : FlatLead.scan pivotCheck 12640 80 = true := by
  decide +kernel

private theorem pivotGroup013_leaf03 : FlatLead.scan pivotCheck 12720 80 = true := by
  decide +kernel

private theorem pivotGroup013_leaf04 : FlatLead.scan pivotCheck 12800 80 = true := by
  decide +kernel

private theorem pivotGroup013_leaf05 : FlatLead.scan pivotCheck 12880 80 = true := by
  decide +kernel

private theorem pivotGroup013_leaf06 : FlatLead.scan pivotCheck 12960 80 = true := by
  decide +kernel

private theorem pivotGroup013_leaf07 : FlatLead.scan pivotCheck 13040 80 = true := by
  decide +kernel

private theorem pivotGroup013_leaf08 : FlatLead.scan pivotCheck 13120 80 = true := by
  decide +kernel

private theorem pivotGroup013_leaf09 : FlatLead.scan pivotCheck 13200 80 = true := by
  decide +kernel

private theorem pivotGroup013_leaf10 : FlatLead.scan pivotCheck 13280 80 = true := by
  decide +kernel

private theorem pivotGroup013_leaf11 : FlatLead.scan pivotCheck 13360 80 = true := by
  decide +kernel

theorem pivotGroup013 : FlatLead.scan pivotCheck 12480 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 12480) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 12480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 12480) (left := 80) (right := 160)
    pivotGroup013_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 12560) (left := 80) (right := 80)
    pivotGroup013_leaf01 pivotGroup013_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 12720) (left := 80) (right := 160)
    pivotGroup013_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 12800) (left := 80) (right := 80)
    pivotGroup013_leaf04 pivotGroup013_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 12960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 12960) (left := 80) (right := 160)
    pivotGroup013_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 13040) (left := 80) (right := 80)
    pivotGroup013_leaf07 pivotGroup013_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 13200) (left := 80) (right := 160)
    pivotGroup013_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 13280) (left := 80) (right := 80)
    pivotGroup013_leaf10 pivotGroup013_leaf11))))

end Elkies28.FinalProof
