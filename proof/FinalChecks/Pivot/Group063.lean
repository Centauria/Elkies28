import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup063_leaf00 : FlatLead.scan pivotCheck 60480 80 = true := by
  decide +kernel

private theorem pivotGroup063_leaf01 : FlatLead.scan pivotCheck 60560 80 = true := by
  decide +kernel

private theorem pivotGroup063_leaf02 : FlatLead.scan pivotCheck 60640 80 = true := by
  decide +kernel

private theorem pivotGroup063_leaf03 : FlatLead.scan pivotCheck 60720 80 = true := by
  decide +kernel

private theorem pivotGroup063_leaf04 : FlatLead.scan pivotCheck 60800 80 = true := by
  decide +kernel

private theorem pivotGroup063_leaf05 : FlatLead.scan pivotCheck 60880 80 = true := by
  decide +kernel

private theorem pivotGroup063_leaf06 : FlatLead.scan pivotCheck 60960 80 = true := by
  decide +kernel

private theorem pivotGroup063_leaf07 : FlatLead.scan pivotCheck 61040 80 = true := by
  decide +kernel

private theorem pivotGroup063_leaf08 : FlatLead.scan pivotCheck 61120 80 = true := by
  decide +kernel

private theorem pivotGroup063_leaf09 : FlatLead.scan pivotCheck 61200 80 = true := by
  decide +kernel

private theorem pivotGroup063_leaf10 : FlatLead.scan pivotCheck 61280 80 = true := by
  decide +kernel

private theorem pivotGroup063_leaf11 : FlatLead.scan pivotCheck 61360 80 = true := by
  decide +kernel

theorem pivotGroup063 : FlatLead.scan pivotCheck 60480 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 60480) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 60480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 60480) (left := 80) (right := 160)
    pivotGroup063_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 60560) (left := 80) (right := 80)
    pivotGroup063_leaf01 pivotGroup063_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 60720) (left := 80) (right := 160)
    pivotGroup063_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 60800) (left := 80) (right := 80)
    pivotGroup063_leaf04 pivotGroup063_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 60960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 60960) (left := 80) (right := 160)
    pivotGroup063_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 61040) (left := 80) (right := 80)
    pivotGroup063_leaf07 pivotGroup063_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 61200) (left := 80) (right := 160)
    pivotGroup063_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 61280) (left := 80) (right := 80)
    pivotGroup063_leaf10 pivotGroup063_leaf11))))

end Elkies28.FinalProof
