import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup057_leaf00 : FlatLead.scan pivotCheck 54720 80 = true := by
  decide +kernel

private theorem pivotGroup057_leaf01 : FlatLead.scan pivotCheck 54800 80 = true := by
  decide +kernel

private theorem pivotGroup057_leaf02 : FlatLead.scan pivotCheck 54880 80 = true := by
  decide +kernel

private theorem pivotGroup057_leaf03 : FlatLead.scan pivotCheck 54960 80 = true := by
  decide +kernel

private theorem pivotGroup057_leaf04 : FlatLead.scan pivotCheck 55040 80 = true := by
  decide +kernel

private theorem pivotGroup057_leaf05 : FlatLead.scan pivotCheck 55120 80 = true := by
  decide +kernel

private theorem pivotGroup057_leaf06 : FlatLead.scan pivotCheck 55200 80 = true := by
  decide +kernel

private theorem pivotGroup057_leaf07 : FlatLead.scan pivotCheck 55280 80 = true := by
  decide +kernel

private theorem pivotGroup057_leaf08 : FlatLead.scan pivotCheck 55360 80 = true := by
  decide +kernel

private theorem pivotGroup057_leaf09 : FlatLead.scan pivotCheck 55440 80 = true := by
  decide +kernel

private theorem pivotGroup057_leaf10 : FlatLead.scan pivotCheck 55520 80 = true := by
  decide +kernel

private theorem pivotGroup057_leaf11 : FlatLead.scan pivotCheck 55600 80 = true := by
  decide +kernel

theorem pivotGroup057 : FlatLead.scan pivotCheck 54720 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 54720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 54720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 54720) (left := 80) (right := 160)
    pivotGroup057_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 54800) (left := 80) (right := 80)
    pivotGroup057_leaf01 pivotGroup057_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 54960) (left := 80) (right := 160)
    pivotGroup057_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 55040) (left := 80) (right := 80)
    pivotGroup057_leaf04 pivotGroup057_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 55200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 55200) (left := 80) (right := 160)
    pivotGroup057_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 55280) (left := 80) (right := 80)
    pivotGroup057_leaf07 pivotGroup057_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 55440) (left := 80) (right := 160)
    pivotGroup057_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 55520) (left := 80) (right := 80)
    pivotGroup057_leaf10 pivotGroup057_leaf11))))

end Elkies28.FinalProof
