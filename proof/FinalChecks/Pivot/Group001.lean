import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup001_leaf00 : FlatLead.scan pivotCheck 960 80 = true := by
  decide +kernel

private theorem pivotGroup001_leaf01 : FlatLead.scan pivotCheck 1040 80 = true := by
  decide +kernel

private theorem pivotGroup001_leaf02 : FlatLead.scan pivotCheck 1120 80 = true := by
  decide +kernel

private theorem pivotGroup001_leaf03 : FlatLead.scan pivotCheck 1200 80 = true := by
  decide +kernel

private theorem pivotGroup001_leaf04 : FlatLead.scan pivotCheck 1280 80 = true := by
  decide +kernel

private theorem pivotGroup001_leaf05 : FlatLead.scan pivotCheck 1360 80 = true := by
  decide +kernel

private theorem pivotGroup001_leaf06 : FlatLead.scan pivotCheck 1440 80 = true := by
  decide +kernel

private theorem pivotGroup001_leaf07 : FlatLead.scan pivotCheck 1520 80 = true := by
  decide +kernel

private theorem pivotGroup001_leaf08 : FlatLead.scan pivotCheck 1600 80 = true := by
  decide +kernel

private theorem pivotGroup001_leaf09 : FlatLead.scan pivotCheck 1680 80 = true := by
  decide +kernel

private theorem pivotGroup001_leaf10 : FlatLead.scan pivotCheck 1760 80 = true := by
  decide +kernel

private theorem pivotGroup001_leaf11 : FlatLead.scan pivotCheck 1840 80 = true := by
  decide +kernel

theorem pivotGroup001 : FlatLead.scan pivotCheck 960 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 960) (left := 80) (right := 160)
    pivotGroup001_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 1040) (left := 80) (right := 80)
    pivotGroup001_leaf01 pivotGroup001_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 1200) (left := 80) (right := 160)
    pivotGroup001_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 1280) (left := 80) (right := 80)
    pivotGroup001_leaf04 pivotGroup001_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 1440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 1440) (left := 80) (right := 160)
    pivotGroup001_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 1520) (left := 80) (right := 80)
    pivotGroup001_leaf07 pivotGroup001_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 1680) (left := 80) (right := 160)
    pivotGroup001_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 1760) (left := 80) (right := 80)
    pivotGroup001_leaf10 pivotGroup001_leaf11))))

end Elkies28.FinalProof
