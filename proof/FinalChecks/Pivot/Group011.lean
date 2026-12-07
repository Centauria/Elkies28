import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup011_leaf00 : FlatLead.scan pivotCheck 10560 80 = true := by
  decide +kernel

private theorem pivotGroup011_leaf01 : FlatLead.scan pivotCheck 10640 80 = true := by
  decide +kernel

private theorem pivotGroup011_leaf02 : FlatLead.scan pivotCheck 10720 80 = true := by
  decide +kernel

private theorem pivotGroup011_leaf03 : FlatLead.scan pivotCheck 10800 80 = true := by
  decide +kernel

private theorem pivotGroup011_leaf04 : FlatLead.scan pivotCheck 10880 80 = true := by
  decide +kernel

private theorem pivotGroup011_leaf05 : FlatLead.scan pivotCheck 10960 80 = true := by
  decide +kernel

private theorem pivotGroup011_leaf06 : FlatLead.scan pivotCheck 11040 80 = true := by
  decide +kernel

private theorem pivotGroup011_leaf07 : FlatLead.scan pivotCheck 11120 80 = true := by
  decide +kernel

private theorem pivotGroup011_leaf08 : FlatLead.scan pivotCheck 11200 80 = true := by
  decide +kernel

private theorem pivotGroup011_leaf09 : FlatLead.scan pivotCheck 11280 80 = true := by
  decide +kernel

private theorem pivotGroup011_leaf10 : FlatLead.scan pivotCheck 11360 80 = true := by
  decide +kernel

private theorem pivotGroup011_leaf11 : FlatLead.scan pivotCheck 11440 80 = true := by
  decide +kernel

theorem pivotGroup011 : FlatLead.scan pivotCheck 10560 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 10560) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 10560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 10560) (left := 80) (right := 160)
    pivotGroup011_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 10640) (left := 80) (right := 80)
    pivotGroup011_leaf01 pivotGroup011_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 10800) (left := 80) (right := 160)
    pivotGroup011_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 10880) (left := 80) (right := 80)
    pivotGroup011_leaf04 pivotGroup011_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 11040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 11040) (left := 80) (right := 160)
    pivotGroup011_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 11120) (left := 80) (right := 80)
    pivotGroup011_leaf07 pivotGroup011_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 11280) (left := 80) (right := 160)
    pivotGroup011_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 11360) (left := 80) (right := 80)
    pivotGroup011_leaf10 pivotGroup011_leaf11))))

end Elkies28.FinalProof
