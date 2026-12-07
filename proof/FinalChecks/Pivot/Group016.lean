import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup016_leaf00 : FlatLead.scan pivotCheck 15360 80 = true := by
  decide +kernel

private theorem pivotGroup016_leaf01 : FlatLead.scan pivotCheck 15440 80 = true := by
  decide +kernel

private theorem pivotGroup016_leaf02 : FlatLead.scan pivotCheck 15520 80 = true := by
  decide +kernel

private theorem pivotGroup016_leaf03 : FlatLead.scan pivotCheck 15600 80 = true := by
  decide +kernel

private theorem pivotGroup016_leaf04 : FlatLead.scan pivotCheck 15680 80 = true := by
  decide +kernel

private theorem pivotGroup016_leaf05 : FlatLead.scan pivotCheck 15760 80 = true := by
  decide +kernel

private theorem pivotGroup016_leaf06 : FlatLead.scan pivotCheck 15840 80 = true := by
  decide +kernel

private theorem pivotGroup016_leaf07 : FlatLead.scan pivotCheck 15920 80 = true := by
  decide +kernel

private theorem pivotGroup016_leaf08 : FlatLead.scan pivotCheck 16000 80 = true := by
  decide +kernel

private theorem pivotGroup016_leaf09 : FlatLead.scan pivotCheck 16080 80 = true := by
  decide +kernel

private theorem pivotGroup016_leaf10 : FlatLead.scan pivotCheck 16160 80 = true := by
  decide +kernel

private theorem pivotGroup016_leaf11 : FlatLead.scan pivotCheck 16240 80 = true := by
  decide +kernel

theorem pivotGroup016 : FlatLead.scan pivotCheck 15360 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 15360) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 15360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 15360) (left := 80) (right := 160)
    pivotGroup016_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 15440) (left := 80) (right := 80)
    pivotGroup016_leaf01 pivotGroup016_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 15600) (left := 80) (right := 160)
    pivotGroup016_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 15680) (left := 80) (right := 80)
    pivotGroup016_leaf04 pivotGroup016_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 15840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 15840) (left := 80) (right := 160)
    pivotGroup016_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 15920) (left := 80) (right := 80)
    pivotGroup016_leaf07 pivotGroup016_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 16080) (left := 80) (right := 160)
    pivotGroup016_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 16160) (left := 80) (right := 80)
    pivotGroup016_leaf10 pivotGroup016_leaf11))))

end Elkies28.FinalProof
