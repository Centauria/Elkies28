import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup072_leaf00 : FlatLead.scan partitionIndexCheck 69120 80 = true := by
  decide +kernel

private theorem partitionGroup072_leaf01 : FlatLead.scan partitionIndexCheck 69200 80 = true := by
  decide +kernel

private theorem partitionGroup072_leaf02 : FlatLead.scan partitionIndexCheck 69280 80 = true := by
  decide +kernel

private theorem partitionGroup072_leaf03 : FlatLead.scan partitionIndexCheck 69360 80 = true := by
  decide +kernel

private theorem partitionGroup072_leaf04 : FlatLead.scan partitionIndexCheck 69440 80 = true := by
  decide +kernel

private theorem partitionGroup072_leaf05 : FlatLead.scan partitionIndexCheck 69520 80 = true := by
  decide +kernel

private theorem partitionGroup072_leaf06 : FlatLead.scan partitionIndexCheck 69600 80 = true := by
  decide +kernel

private theorem partitionGroup072_leaf07 : FlatLead.scan partitionIndexCheck 69680 80 = true := by
  decide +kernel

private theorem partitionGroup072_leaf08 : FlatLead.scan partitionIndexCheck 69760 80 = true := by
  decide +kernel

private theorem partitionGroup072_leaf09 : FlatLead.scan partitionIndexCheck 69840 80 = true := by
  decide +kernel

private theorem partitionGroup072_leaf10 : FlatLead.scan partitionIndexCheck 69920 80 = true := by
  decide +kernel

private theorem partitionGroup072_leaf11 : FlatLead.scan partitionIndexCheck 70000 80 = true := by
  decide +kernel

theorem partitionGroup072 : FlatLead.scan partitionIndexCheck 69120 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 69120) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 69120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 69120) (left := 80) (right := 160)
    partitionGroup072_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 69200) (left := 80) (right := 80)
    partitionGroup072_leaf01 partitionGroup072_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 69360) (left := 80) (right := 160)
    partitionGroup072_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 69440) (left := 80) (right := 80)
    partitionGroup072_leaf04 partitionGroup072_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 69600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 69600) (left := 80) (right := 160)
    partitionGroup072_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 69680) (left := 80) (right := 80)
    partitionGroup072_leaf07 partitionGroup072_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 69840) (left := 80) (right := 160)
    partitionGroup072_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 69920) (left := 80) (right := 80)
    partitionGroup072_leaf10 partitionGroup072_leaf11))))

end Elkies28.FinalProof
