import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup051_leaf00 : FlatLead.scan partitionIndexCheck 48960 80 = true := by
  decide +kernel

private theorem partitionGroup051_leaf01 : FlatLead.scan partitionIndexCheck 49040 80 = true := by
  decide +kernel

private theorem partitionGroup051_leaf02 : FlatLead.scan partitionIndexCheck 49120 80 = true := by
  decide +kernel

private theorem partitionGroup051_leaf03 : FlatLead.scan partitionIndexCheck 49200 80 = true := by
  decide +kernel

private theorem partitionGroup051_leaf04 : FlatLead.scan partitionIndexCheck 49280 80 = true := by
  decide +kernel

private theorem partitionGroup051_leaf05 : FlatLead.scan partitionIndexCheck 49360 80 = true := by
  decide +kernel

private theorem partitionGroup051_leaf06 : FlatLead.scan partitionIndexCheck 49440 80 = true := by
  decide +kernel

private theorem partitionGroup051_leaf07 : FlatLead.scan partitionIndexCheck 49520 80 = true := by
  decide +kernel

private theorem partitionGroup051_leaf08 : FlatLead.scan partitionIndexCheck 49600 80 = true := by
  decide +kernel

private theorem partitionGroup051_leaf09 : FlatLead.scan partitionIndexCheck 49680 80 = true := by
  decide +kernel

private theorem partitionGroup051_leaf10 : FlatLead.scan partitionIndexCheck 49760 80 = true := by
  decide +kernel

private theorem partitionGroup051_leaf11 : FlatLead.scan partitionIndexCheck 49840 80 = true := by
  decide +kernel

theorem partitionGroup051 : FlatLead.scan partitionIndexCheck 48960 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 48960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 48960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 48960) (left := 80) (right := 160)
    partitionGroup051_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 49040) (left := 80) (right := 80)
    partitionGroup051_leaf01 partitionGroup051_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 49200) (left := 80) (right := 160)
    partitionGroup051_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 49280) (left := 80) (right := 80)
    partitionGroup051_leaf04 partitionGroup051_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 49440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 49440) (left := 80) (right := 160)
    partitionGroup051_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 49520) (left := 80) (right := 80)
    partitionGroup051_leaf07 partitionGroup051_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 49680) (left := 80) (right := 160)
    partitionGroup051_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 49760) (left := 80) (right := 80)
    partitionGroup051_leaf10 partitionGroup051_leaf11))))

end Elkies28.FinalProof
