import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup054_leaf00 : FlatLead.scan pivotCheck 51840 80 = true := by
  decide +kernel

private theorem pivotGroup054_leaf01 : FlatLead.scan pivotCheck 51920 80 = true := by
  decide +kernel

private theorem pivotGroup054_leaf02 : FlatLead.scan pivotCheck 52000 80 = true := by
  decide +kernel

private theorem pivotGroup054_leaf03 : FlatLead.scan pivotCheck 52080 80 = true := by
  decide +kernel

private theorem pivotGroup054_leaf04 : FlatLead.scan pivotCheck 52160 80 = true := by
  decide +kernel

private theorem pivotGroup054_leaf05 : FlatLead.scan pivotCheck 52240 80 = true := by
  decide +kernel

private theorem pivotGroup054_leaf06 : FlatLead.scan pivotCheck 52320 80 = true := by
  decide +kernel

private theorem pivotGroup054_leaf07 : FlatLead.scan pivotCheck 52400 80 = true := by
  decide +kernel

private theorem pivotGroup054_leaf08 : FlatLead.scan pivotCheck 52480 80 = true := by
  decide +kernel

private theorem pivotGroup054_leaf09 : FlatLead.scan pivotCheck 52560 80 = true := by
  decide +kernel

private theorem pivotGroup054_leaf10 : FlatLead.scan pivotCheck 52640 80 = true := by
  decide +kernel

private theorem pivotGroup054_leaf11 : FlatLead.scan pivotCheck 52720 80 = true := by
  decide +kernel

theorem pivotGroup054 : FlatLead.scan pivotCheck 51840 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 51840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 51840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 51840) (left := 80) (right := 160)
    pivotGroup054_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 51920) (left := 80) (right := 80)
    pivotGroup054_leaf01 pivotGroup054_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 52080) (left := 80) (right := 160)
    pivotGroup054_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 52160) (left := 80) (right := 80)
    pivotGroup054_leaf04 pivotGroup054_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 52320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 52320) (left := 80) (right := 160)
    pivotGroup054_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 52400) (left := 80) (right := 80)
    pivotGroup054_leaf07 pivotGroup054_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 52560) (left := 80) (right := 160)
    pivotGroup054_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 52640) (left := 80) (right := 80)
    pivotGroup054_leaf10 pivotGroup054_leaf11))))

end Elkies28.FinalProof
