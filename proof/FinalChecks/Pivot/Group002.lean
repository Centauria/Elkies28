import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup002_leaf00 : FlatLead.scan pivotCheck 1920 80 = true := by
  decide +kernel

private theorem pivotGroup002_leaf01 : FlatLead.scan pivotCheck 2000 80 = true := by
  decide +kernel

private theorem pivotGroup002_leaf02 : FlatLead.scan pivotCheck 2080 80 = true := by
  decide +kernel

private theorem pivotGroup002_leaf03 : FlatLead.scan pivotCheck 2160 80 = true := by
  decide +kernel

private theorem pivotGroup002_leaf04 : FlatLead.scan pivotCheck 2240 80 = true := by
  decide +kernel

private theorem pivotGroup002_leaf05 : FlatLead.scan pivotCheck 2320 80 = true := by
  decide +kernel

private theorem pivotGroup002_leaf06 : FlatLead.scan pivotCheck 2400 80 = true := by
  decide +kernel

private theorem pivotGroup002_leaf07 : FlatLead.scan pivotCheck 2480 80 = true := by
  decide +kernel

private theorem pivotGroup002_leaf08 : FlatLead.scan pivotCheck 2560 80 = true := by
  decide +kernel

private theorem pivotGroup002_leaf09 : FlatLead.scan pivotCheck 2640 80 = true := by
  decide +kernel

private theorem pivotGroup002_leaf10 : FlatLead.scan pivotCheck 2720 80 = true := by
  decide +kernel

private theorem pivotGroup002_leaf11 : FlatLead.scan pivotCheck 2800 80 = true := by
  decide +kernel

theorem pivotGroup002 : FlatLead.scan pivotCheck 1920 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 1920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 1920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 1920) (left := 80) (right := 160)
    pivotGroup002_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 2000) (left := 80) (right := 80)
    pivotGroup002_leaf01 pivotGroup002_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 2160) (left := 80) (right := 160)
    pivotGroup002_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 2240) (left := 80) (right := 80)
    pivotGroup002_leaf04 pivotGroup002_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 2400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 2400) (left := 80) (right := 160)
    pivotGroup002_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 2480) (left := 80) (right := 80)
    pivotGroup002_leaf07 pivotGroup002_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 2640) (left := 80) (right := 160)
    pivotGroup002_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 2720) (left := 80) (right := 80)
    pivotGroup002_leaf10 pivotGroup002_leaf11))))

end Elkies28.FinalProof
