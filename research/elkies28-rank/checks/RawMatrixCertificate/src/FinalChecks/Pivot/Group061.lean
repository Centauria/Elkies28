import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup061_leaf00 : FlatLead.scan pivotCheck 58560 80 = true := by
  decide +kernel

private theorem pivotGroup061_leaf01 : FlatLead.scan pivotCheck 58640 80 = true := by
  decide +kernel

private theorem pivotGroup061_leaf02 : FlatLead.scan pivotCheck 58720 80 = true := by
  decide +kernel

private theorem pivotGroup061_leaf03 : FlatLead.scan pivotCheck 58800 80 = true := by
  decide +kernel

private theorem pivotGroup061_leaf04 : FlatLead.scan pivotCheck 58880 80 = true := by
  decide +kernel

private theorem pivotGroup061_leaf05 : FlatLead.scan pivotCheck 58960 80 = true := by
  decide +kernel

private theorem pivotGroup061_leaf06 : FlatLead.scan pivotCheck 59040 80 = true := by
  decide +kernel

private theorem pivotGroup061_leaf07 : FlatLead.scan pivotCheck 59120 80 = true := by
  decide +kernel

private theorem pivotGroup061_leaf08 : FlatLead.scan pivotCheck 59200 80 = true := by
  decide +kernel

private theorem pivotGroup061_leaf09 : FlatLead.scan pivotCheck 59280 80 = true := by
  decide +kernel

private theorem pivotGroup061_leaf10 : FlatLead.scan pivotCheck 59360 80 = true := by
  decide +kernel

private theorem pivotGroup061_leaf11 : FlatLead.scan pivotCheck 59440 80 = true := by
  decide +kernel

theorem pivotGroup061 : FlatLead.scan pivotCheck 58560 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 58560) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 58560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 58560) (left := 80) (right := 160)
    pivotGroup061_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 58640) (left := 80) (right := 80)
    pivotGroup061_leaf01 pivotGroup061_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 58800) (left := 80) (right := 160)
    pivotGroup061_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 58880) (left := 80) (right := 80)
    pivotGroup061_leaf04 pivotGroup061_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 59040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 59040) (left := 80) (right := 160)
    pivotGroup061_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 59120) (left := 80) (right := 80)
    pivotGroup061_leaf07 pivotGroup061_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 59280) (left := 80) (right := 160)
    pivotGroup061_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 59360) (left := 80) (right := 80)
    pivotGroup061_leaf10 pivotGroup061_leaf11))))

end Elkies28.FinalProof
