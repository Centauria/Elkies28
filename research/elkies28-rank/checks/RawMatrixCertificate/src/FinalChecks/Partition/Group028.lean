import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup028_leaf00 : FlatLead.scan partitionIndexCheck 26880 80 = true := by
  decide +kernel

private theorem partitionGroup028_leaf01 : FlatLead.scan partitionIndexCheck 26960 80 = true := by
  decide +kernel

private theorem partitionGroup028_leaf02 : FlatLead.scan partitionIndexCheck 27040 80 = true := by
  decide +kernel

private theorem partitionGroup028_leaf03 : FlatLead.scan partitionIndexCheck 27120 80 = true := by
  decide +kernel

private theorem partitionGroup028_leaf04 : FlatLead.scan partitionIndexCheck 27200 80 = true := by
  decide +kernel

private theorem partitionGroup028_leaf05 : FlatLead.scan partitionIndexCheck 27280 80 = true := by
  decide +kernel

private theorem partitionGroup028_leaf06 : FlatLead.scan partitionIndexCheck 27360 80 = true := by
  decide +kernel

private theorem partitionGroup028_leaf07 : FlatLead.scan partitionIndexCheck 27440 80 = true := by
  decide +kernel

private theorem partitionGroup028_leaf08 : FlatLead.scan partitionIndexCheck 27520 80 = true := by
  decide +kernel

private theorem partitionGroup028_leaf09 : FlatLead.scan partitionIndexCheck 27600 80 = true := by
  decide +kernel

private theorem partitionGroup028_leaf10 : FlatLead.scan partitionIndexCheck 27680 80 = true := by
  decide +kernel

private theorem partitionGroup028_leaf11 : FlatLead.scan partitionIndexCheck 27760 80 = true := by
  decide +kernel

theorem partitionGroup028 : FlatLead.scan partitionIndexCheck 26880 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 26880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 26880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 26880) (left := 80) (right := 160)
    partitionGroup028_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 26960) (left := 80) (right := 80)
    partitionGroup028_leaf01 partitionGroup028_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 27120) (left := 80) (right := 160)
    partitionGroup028_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 27200) (left := 80) (right := 80)
    partitionGroup028_leaf04 partitionGroup028_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 27360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 27360) (left := 80) (right := 160)
    partitionGroup028_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 27440) (left := 80) (right := 80)
    partitionGroup028_leaf07 partitionGroup028_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 27600) (left := 80) (right := 160)
    partitionGroup028_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 27680) (left := 80) (right := 80)
    partitionGroup028_leaf10 partitionGroup028_leaf11))))

end Elkies28.FinalProof
