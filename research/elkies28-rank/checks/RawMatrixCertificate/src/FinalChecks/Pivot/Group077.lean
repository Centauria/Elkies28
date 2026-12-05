import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup077_leaf00 : FlatLead.scan pivotCheck 73920 80 = true := by
  decide +kernel

private theorem pivotGroup077_leaf01 : FlatLead.scan pivotCheck 74000 80 = true := by
  decide +kernel

private theorem pivotGroup077_leaf02 : FlatLead.scan pivotCheck 74080 80 = true := by
  decide +kernel

private theorem pivotGroup077_leaf03 : FlatLead.scan pivotCheck 74160 80 = true := by
  decide +kernel

private theorem pivotGroup077_leaf04 : FlatLead.scan pivotCheck 74240 80 = true := by
  decide +kernel

private theorem pivotGroup077_leaf05 : FlatLead.scan pivotCheck 74320 80 = true := by
  decide +kernel

private theorem pivotGroup077_leaf06 : FlatLead.scan pivotCheck 74400 80 = true := by
  decide +kernel

private theorem pivotGroup077_leaf07 : FlatLead.scan pivotCheck 74480 80 = true := by
  decide +kernel

private theorem pivotGroup077_leaf08 : FlatLead.scan pivotCheck 74560 80 = true := by
  decide +kernel

private theorem pivotGroup077_leaf09 : FlatLead.scan pivotCheck 74640 80 = true := by
  decide +kernel

private theorem pivotGroup077_leaf10 : FlatLead.scan pivotCheck 74720 80 = true := by
  decide +kernel

private theorem pivotGroup077_leaf11 : FlatLead.scan pivotCheck 74800 80 = true := by
  decide +kernel

theorem pivotGroup077 : FlatLead.scan pivotCheck 73920 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 73920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 73920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 73920) (left := 80) (right := 160)
    pivotGroup077_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 74000) (left := 80) (right := 80)
    pivotGroup077_leaf01 pivotGroup077_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 74160) (left := 80) (right := 160)
    pivotGroup077_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 74240) (left := 80) (right := 80)
    pivotGroup077_leaf04 pivotGroup077_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 74400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 74400) (left := 80) (right := 160)
    pivotGroup077_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 74480) (left := 80) (right := 80)
    pivotGroup077_leaf07 pivotGroup077_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 74640) (left := 80) (right := 160)
    pivotGroup077_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 74720) (left := 80) (right := 80)
    pivotGroup077_leaf10 pivotGroup077_leaf11))))

end Elkies28.FinalProof
