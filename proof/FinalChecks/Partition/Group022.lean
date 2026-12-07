import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup022_leaf00 : FlatLead.scan partitionIndexCheck 21120 80 = true := by
  decide +kernel

private theorem partitionGroup022_leaf01 : FlatLead.scan partitionIndexCheck 21200 80 = true := by
  decide +kernel

private theorem partitionGroup022_leaf02 : FlatLead.scan partitionIndexCheck 21280 80 = true := by
  decide +kernel

private theorem partitionGroup022_leaf03 : FlatLead.scan partitionIndexCheck 21360 80 = true := by
  decide +kernel

private theorem partitionGroup022_leaf04 : FlatLead.scan partitionIndexCheck 21440 80 = true := by
  decide +kernel

private theorem partitionGroup022_leaf05 : FlatLead.scan partitionIndexCheck 21520 80 = true := by
  decide +kernel

private theorem partitionGroup022_leaf06 : FlatLead.scan partitionIndexCheck 21600 80 = true := by
  decide +kernel

private theorem partitionGroup022_leaf07 : FlatLead.scan partitionIndexCheck 21680 80 = true := by
  decide +kernel

private theorem partitionGroup022_leaf08 : FlatLead.scan partitionIndexCheck 21760 80 = true := by
  decide +kernel

private theorem partitionGroup022_leaf09 : FlatLead.scan partitionIndexCheck 21840 80 = true := by
  decide +kernel

private theorem partitionGroup022_leaf10 : FlatLead.scan partitionIndexCheck 21920 80 = true := by
  decide +kernel

private theorem partitionGroup022_leaf11 : FlatLead.scan partitionIndexCheck 22000 80 = true := by
  decide +kernel

theorem partitionGroup022 : FlatLead.scan partitionIndexCheck 21120 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 21120) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 21120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 21120) (left := 80) (right := 160)
    partitionGroup022_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 21200) (left := 80) (right := 80)
    partitionGroup022_leaf01 partitionGroup022_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 21360) (left := 80) (right := 160)
    partitionGroup022_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 21440) (left := 80) (right := 80)
    partitionGroup022_leaf04 partitionGroup022_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 21600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 21600) (left := 80) (right := 160)
    partitionGroup022_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 21680) (left := 80) (right := 80)
    partitionGroup022_leaf07 partitionGroup022_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 21840) (left := 80) (right := 160)
    partitionGroup022_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 21920) (left := 80) (right := 80)
    partitionGroup022_leaf10 partitionGroup022_leaf11))))

end Elkies28.FinalProof
