import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup024_leaf00 : FlatLead.scan pivotCheck 23040 80 = true := by
  decide +kernel

private theorem pivotGroup024_leaf01 : FlatLead.scan pivotCheck 23120 80 = true := by
  decide +kernel

private theorem pivotGroup024_leaf02 : FlatLead.scan pivotCheck 23200 80 = true := by
  decide +kernel

private theorem pivotGroup024_leaf03 : FlatLead.scan pivotCheck 23280 80 = true := by
  decide +kernel

private theorem pivotGroup024_leaf04 : FlatLead.scan pivotCheck 23360 80 = true := by
  decide +kernel

private theorem pivotGroup024_leaf05 : FlatLead.scan pivotCheck 23440 80 = true := by
  decide +kernel

private theorem pivotGroup024_leaf06 : FlatLead.scan pivotCheck 23520 80 = true := by
  decide +kernel

private theorem pivotGroup024_leaf07 : FlatLead.scan pivotCheck 23600 80 = true := by
  decide +kernel

private theorem pivotGroup024_leaf08 : FlatLead.scan pivotCheck 23680 80 = true := by
  decide +kernel

private theorem pivotGroup024_leaf09 : FlatLead.scan pivotCheck 23760 80 = true := by
  decide +kernel

private theorem pivotGroup024_leaf10 : FlatLead.scan pivotCheck 23840 80 = true := by
  decide +kernel

private theorem pivotGroup024_leaf11 : FlatLead.scan pivotCheck 23920 80 = true := by
  decide +kernel

theorem pivotGroup024 : FlatLead.scan pivotCheck 23040 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 23040) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 23040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 23040) (left := 80) (right := 160)
    pivotGroup024_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 23120) (left := 80) (right := 80)
    pivotGroup024_leaf01 pivotGroup024_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 23280) (left := 80) (right := 160)
    pivotGroup024_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 23360) (left := 80) (right := 80)
    pivotGroup024_leaf04 pivotGroup024_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 23520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 23520) (left := 80) (right := 160)
    pivotGroup024_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 23600) (left := 80) (right := 80)
    pivotGroup024_leaf07 pivotGroup024_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 23760) (left := 80) (right := 160)
    pivotGroup024_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 23840) (left := 80) (right := 80)
    pivotGroup024_leaf10 pivotGroup024_leaf11))))

end Elkies28.FinalProof
