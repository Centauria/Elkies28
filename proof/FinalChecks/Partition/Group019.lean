import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup019_leaf00 : FlatLead.scan partitionIndexCheck 18240 80 = true := by
  decide +kernel

private theorem partitionGroup019_leaf01 : FlatLead.scan partitionIndexCheck 18320 80 = true := by
  decide +kernel

private theorem partitionGroup019_leaf02 : FlatLead.scan partitionIndexCheck 18400 80 = true := by
  decide +kernel

private theorem partitionGroup019_leaf03 : FlatLead.scan partitionIndexCheck 18480 80 = true := by
  decide +kernel

private theorem partitionGroup019_leaf04 : FlatLead.scan partitionIndexCheck 18560 80 = true := by
  decide +kernel

private theorem partitionGroup019_leaf05 : FlatLead.scan partitionIndexCheck 18640 80 = true := by
  decide +kernel

private theorem partitionGroup019_leaf06 : FlatLead.scan partitionIndexCheck 18720 80 = true := by
  decide +kernel

private theorem partitionGroup019_leaf07 : FlatLead.scan partitionIndexCheck 18800 80 = true := by
  decide +kernel

private theorem partitionGroup019_leaf08 : FlatLead.scan partitionIndexCheck 18880 80 = true := by
  decide +kernel

private theorem partitionGroup019_leaf09 : FlatLead.scan partitionIndexCheck 18960 80 = true := by
  decide +kernel

private theorem partitionGroup019_leaf10 : FlatLead.scan partitionIndexCheck 19040 80 = true := by
  decide +kernel

private theorem partitionGroup019_leaf11 : FlatLead.scan partitionIndexCheck 19120 80 = true := by
  decide +kernel

theorem partitionGroup019 : FlatLead.scan partitionIndexCheck 18240 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 18240) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 18240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 18240) (left := 80) (right := 160)
    partitionGroup019_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 18320) (left := 80) (right := 80)
    partitionGroup019_leaf01 partitionGroup019_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 18480) (left := 80) (right := 160)
    partitionGroup019_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 18560) (left := 80) (right := 80)
    partitionGroup019_leaf04 partitionGroup019_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 18720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 18720) (left := 80) (right := 160)
    partitionGroup019_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 18800) (left := 80) (right := 80)
    partitionGroup019_leaf07 partitionGroup019_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 18960) (left := 80) (right := 160)
    partitionGroup019_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 19040) (left := 80) (right := 80)
    partitionGroup019_leaf10 partitionGroup019_leaf11))))

end Elkies28.FinalProof
