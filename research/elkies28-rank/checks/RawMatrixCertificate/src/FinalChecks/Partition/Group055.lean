import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup055_leaf00 : FlatLead.scan partitionIndexCheck 52800 80 = true := by
  decide +kernel

private theorem partitionGroup055_leaf01 : FlatLead.scan partitionIndexCheck 52880 80 = true := by
  decide +kernel

private theorem partitionGroup055_leaf02 : FlatLead.scan partitionIndexCheck 52960 80 = true := by
  decide +kernel

private theorem partitionGroup055_leaf03 : FlatLead.scan partitionIndexCheck 53040 80 = true := by
  decide +kernel

private theorem partitionGroup055_leaf04 : FlatLead.scan partitionIndexCheck 53120 80 = true := by
  decide +kernel

private theorem partitionGroup055_leaf05 : FlatLead.scan partitionIndexCheck 53200 80 = true := by
  decide +kernel

private theorem partitionGroup055_leaf06 : FlatLead.scan partitionIndexCheck 53280 80 = true := by
  decide +kernel

private theorem partitionGroup055_leaf07 : FlatLead.scan partitionIndexCheck 53360 80 = true := by
  decide +kernel

private theorem partitionGroup055_leaf08 : FlatLead.scan partitionIndexCheck 53440 80 = true := by
  decide +kernel

private theorem partitionGroup055_leaf09 : FlatLead.scan partitionIndexCheck 53520 80 = true := by
  decide +kernel

private theorem partitionGroup055_leaf10 : FlatLead.scan partitionIndexCheck 53600 80 = true := by
  decide +kernel

private theorem partitionGroup055_leaf11 : FlatLead.scan partitionIndexCheck 53680 80 = true := by
  decide +kernel

theorem partitionGroup055 : FlatLead.scan partitionIndexCheck 52800 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 52800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 52800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 52800) (left := 80) (right := 160)
    partitionGroup055_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 52880) (left := 80) (right := 80)
    partitionGroup055_leaf01 partitionGroup055_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 53040) (left := 80) (right := 160)
    partitionGroup055_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 53120) (left := 80) (right := 80)
    partitionGroup055_leaf04 partitionGroup055_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 53280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 53280) (left := 80) (right := 160)
    partitionGroup055_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 53360) (left := 80) (right := 80)
    partitionGroup055_leaf07 partitionGroup055_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 53520) (left := 80) (right := 160)
    partitionGroup055_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 53600) (left := 80) (right := 80)
    partitionGroup055_leaf10 partitionGroup055_leaf11))))

end Elkies28.FinalProof
