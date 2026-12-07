import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup049_leaf00 : FlatLead.scan pivotCheck 47040 80 = true := by
  decide +kernel

private theorem pivotGroup049_leaf01 : FlatLead.scan pivotCheck 47120 80 = true := by
  decide +kernel

private theorem pivotGroup049_leaf02 : FlatLead.scan pivotCheck 47200 80 = true := by
  decide +kernel

private theorem pivotGroup049_leaf03 : FlatLead.scan pivotCheck 47280 80 = true := by
  decide +kernel

private theorem pivotGroup049_leaf04 : FlatLead.scan pivotCheck 47360 80 = true := by
  decide +kernel

private theorem pivotGroup049_leaf05 : FlatLead.scan pivotCheck 47440 80 = true := by
  decide +kernel

private theorem pivotGroup049_leaf06 : FlatLead.scan pivotCheck 47520 80 = true := by
  decide +kernel

private theorem pivotGroup049_leaf07 : FlatLead.scan pivotCheck 47600 80 = true := by
  decide +kernel

private theorem pivotGroup049_leaf08 : FlatLead.scan pivotCheck 47680 80 = true := by
  decide +kernel

private theorem pivotGroup049_leaf09 : FlatLead.scan pivotCheck 47760 80 = true := by
  decide +kernel

private theorem pivotGroup049_leaf10 : FlatLead.scan pivotCheck 47840 80 = true := by
  decide +kernel

private theorem pivotGroup049_leaf11 : FlatLead.scan pivotCheck 47920 80 = true := by
  decide +kernel

theorem pivotGroup049 : FlatLead.scan pivotCheck 47040 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 47040) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 47040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 47040) (left := 80) (right := 160)
    pivotGroup049_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 47120) (left := 80) (right := 80)
    pivotGroup049_leaf01 pivotGroup049_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 47280) (left := 80) (right := 160)
    pivotGroup049_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 47360) (left := 80) (right := 80)
    pivotGroup049_leaf04 pivotGroup049_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 47520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 47520) (left := 80) (right := 160)
    pivotGroup049_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 47600) (left := 80) (right := 80)
    pivotGroup049_leaf07 pivotGroup049_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 47760) (left := 80) (right := 160)
    pivotGroup049_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 47840) (left := 80) (right := 80)
    pivotGroup049_leaf10 pivotGroup049_leaf11))))

end Elkies28.FinalProof
