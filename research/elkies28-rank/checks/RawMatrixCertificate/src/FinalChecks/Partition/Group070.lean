import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup070_leaf00 : FlatLead.scan partitionIndexCheck 67200 80 = true := by
  decide +kernel

private theorem partitionGroup070_leaf01 : FlatLead.scan partitionIndexCheck 67280 80 = true := by
  decide +kernel

private theorem partitionGroup070_leaf02 : FlatLead.scan partitionIndexCheck 67360 80 = true := by
  decide +kernel

private theorem partitionGroup070_leaf03 : FlatLead.scan partitionIndexCheck 67440 80 = true := by
  decide +kernel

private theorem partitionGroup070_leaf04 : FlatLead.scan partitionIndexCheck 67520 80 = true := by
  decide +kernel

private theorem partitionGroup070_leaf05 : FlatLead.scan partitionIndexCheck 67600 80 = true := by
  decide +kernel

private theorem partitionGroup070_leaf06 : FlatLead.scan partitionIndexCheck 67680 80 = true := by
  decide +kernel

private theorem partitionGroup070_leaf07 : FlatLead.scan partitionIndexCheck 67760 80 = true := by
  decide +kernel

private theorem partitionGroup070_leaf08 : FlatLead.scan partitionIndexCheck 67840 80 = true := by
  decide +kernel

private theorem partitionGroup070_leaf09 : FlatLead.scan partitionIndexCheck 67920 80 = true := by
  decide +kernel

private theorem partitionGroup070_leaf10 : FlatLead.scan partitionIndexCheck 68000 80 = true := by
  decide +kernel

private theorem partitionGroup070_leaf11 : FlatLead.scan partitionIndexCheck 68080 80 = true := by
  decide +kernel

theorem partitionGroup070 : FlatLead.scan partitionIndexCheck 67200 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 67200) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 67200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 67200) (left := 80) (right := 160)
    partitionGroup070_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 67280) (left := 80) (right := 80)
    partitionGroup070_leaf01 partitionGroup070_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 67440) (left := 80) (right := 160)
    partitionGroup070_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 67520) (left := 80) (right := 80)
    partitionGroup070_leaf04 partitionGroup070_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 67680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 67680) (left := 80) (right := 160)
    partitionGroup070_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 67760) (left := 80) (right := 80)
    partitionGroup070_leaf07 partitionGroup070_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 67920) (left := 80) (right := 160)
    partitionGroup070_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 68000) (left := 80) (right := 80)
    partitionGroup070_leaf10 partitionGroup070_leaf11))))

end Elkies28.FinalProof
