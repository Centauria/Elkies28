import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup010_leaf00 : FlatLead.scan pivotCheck 9600 80 = true := by
  decide +kernel

private theorem pivotGroup010_leaf01 : FlatLead.scan pivotCheck 9680 80 = true := by
  decide +kernel

private theorem pivotGroup010_leaf02 : FlatLead.scan pivotCheck 9760 80 = true := by
  decide +kernel

private theorem pivotGroup010_leaf03 : FlatLead.scan pivotCheck 9840 80 = true := by
  decide +kernel

private theorem pivotGroup010_leaf04 : FlatLead.scan pivotCheck 9920 80 = true := by
  decide +kernel

private theorem pivotGroup010_leaf05 : FlatLead.scan pivotCheck 10000 80 = true := by
  decide +kernel

private theorem pivotGroup010_leaf06 : FlatLead.scan pivotCheck 10080 80 = true := by
  decide +kernel

private theorem pivotGroup010_leaf07 : FlatLead.scan pivotCheck 10160 80 = true := by
  decide +kernel

private theorem pivotGroup010_leaf08 : FlatLead.scan pivotCheck 10240 80 = true := by
  decide +kernel

private theorem pivotGroup010_leaf09 : FlatLead.scan pivotCheck 10320 80 = true := by
  decide +kernel

private theorem pivotGroup010_leaf10 : FlatLead.scan pivotCheck 10400 80 = true := by
  decide +kernel

private theorem pivotGroup010_leaf11 : FlatLead.scan pivotCheck 10480 80 = true := by
  decide +kernel

theorem pivotGroup010 : FlatLead.scan pivotCheck 9600 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 9600) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 9600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 9600) (left := 80) (right := 160)
    pivotGroup010_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 9680) (left := 80) (right := 80)
    pivotGroup010_leaf01 pivotGroup010_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 9840) (left := 80) (right := 160)
    pivotGroup010_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 9920) (left := 80) (right := 80)
    pivotGroup010_leaf04 pivotGroup010_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 10080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 10080) (left := 80) (right := 160)
    pivotGroup010_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 10160) (left := 80) (right := 80)
    pivotGroup010_leaf07 pivotGroup010_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 10320) (left := 80) (right := 160)
    pivotGroup010_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 10400) (left := 80) (right := 80)
    pivotGroup010_leaf10 pivotGroup010_leaf11))))

end Elkies28.FinalProof
