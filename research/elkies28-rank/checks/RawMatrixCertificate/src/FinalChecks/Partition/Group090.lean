import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup090_leaf00 : FlatLead.scan partitionIndexCheck 86400 80 = true := by
  decide +kernel

private theorem partitionGroup090_leaf01 : FlatLead.scan partitionIndexCheck 86480 80 = true := by
  decide +kernel

private theorem partitionGroup090_leaf02 : FlatLead.scan partitionIndexCheck 86560 80 = true := by
  decide +kernel

private theorem partitionGroup090_leaf03 : FlatLead.scan partitionIndexCheck 86640 80 = true := by
  decide +kernel

private theorem partitionGroup090_leaf04 : FlatLead.scan partitionIndexCheck 86720 80 = true := by
  decide +kernel

private theorem partitionGroup090_leaf05 : FlatLead.scan partitionIndexCheck 86800 80 = true := by
  decide +kernel

private theorem partitionGroup090_leaf06 : FlatLead.scan partitionIndexCheck 86880 80 = true := by
  decide +kernel

private theorem partitionGroup090_leaf07 : FlatLead.scan partitionIndexCheck 86960 80 = true := by
  decide +kernel

private theorem partitionGroup090_leaf08 : FlatLead.scan partitionIndexCheck 87040 80 = true := by
  decide +kernel

private theorem partitionGroup090_leaf09 : FlatLead.scan partitionIndexCheck 87120 80 = true := by
  decide +kernel

private theorem partitionGroup090_leaf10 : FlatLead.scan partitionIndexCheck 87200 80 = true := by
  decide +kernel

private theorem partitionGroup090_leaf11 : FlatLead.scan partitionIndexCheck 87280 80 = true := by
  decide +kernel

theorem partitionGroup090 : FlatLead.scan partitionIndexCheck 86400 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 86400) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 86400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 86400) (left := 80) (right := 160)
    partitionGroup090_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 86480) (left := 80) (right := 80)
    partitionGroup090_leaf01 partitionGroup090_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 86640) (left := 80) (right := 160)
    partitionGroup090_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 86720) (left := 80) (right := 80)
    partitionGroup090_leaf04 partitionGroup090_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 86880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 86880) (left := 80) (right := 160)
    partitionGroup090_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 86960) (left := 80) (right := 80)
    partitionGroup090_leaf07 partitionGroup090_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 87120) (left := 80) (right := 160)
    partitionGroup090_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 87200) (left := 80) (right := 80)
    partitionGroup090_leaf10 partitionGroup090_leaf11))))

end Elkies28.FinalProof
