import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup093_leaf00 : FlatLead.scan partitionIndexCheck 89280 80 = true := by
  decide +kernel

private theorem partitionGroup093_leaf01 : FlatLead.scan partitionIndexCheck 89360 80 = true := by
  decide +kernel

private theorem partitionGroup093_leaf02 : FlatLead.scan partitionIndexCheck 89440 80 = true := by
  decide +kernel

private theorem partitionGroup093_leaf03 : FlatLead.scan partitionIndexCheck 89520 80 = true := by
  decide +kernel

private theorem partitionGroup093_leaf04 : FlatLead.scan partitionIndexCheck 89600 80 = true := by
  decide +kernel

private theorem partitionGroup093_leaf05 : FlatLead.scan partitionIndexCheck 89680 80 = true := by
  decide +kernel

private theorem partitionGroup093_leaf06 : FlatLead.scan partitionIndexCheck 89760 80 = true := by
  decide +kernel

private theorem partitionGroup093_leaf07 : FlatLead.scan partitionIndexCheck 89840 80 = true := by
  decide +kernel

private theorem partitionGroup093_leaf08 : FlatLead.scan partitionIndexCheck 89920 80 = true := by
  decide +kernel

private theorem partitionGroup093_leaf09 : FlatLead.scan partitionIndexCheck 90000 80 = true := by
  decide +kernel

private theorem partitionGroup093_leaf10 : FlatLead.scan partitionIndexCheck 90080 80 = true := by
  decide +kernel

private theorem partitionGroup093_leaf11 : FlatLead.scan partitionIndexCheck 90160 80 = true := by
  decide +kernel

theorem partitionGroup093 : FlatLead.scan partitionIndexCheck 89280 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 89280) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 89280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 89280) (left := 80) (right := 160)
    partitionGroup093_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 89360) (left := 80) (right := 80)
    partitionGroup093_leaf01 partitionGroup093_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 89520) (left := 80) (right := 160)
    partitionGroup093_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 89600) (left := 80) (right := 80)
    partitionGroup093_leaf04 partitionGroup093_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 89760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 89760) (left := 80) (right := 160)
    partitionGroup093_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 89840) (left := 80) (right := 80)
    partitionGroup093_leaf07 partitionGroup093_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 90000) (left := 80) (right := 160)
    partitionGroup093_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 90080) (left := 80) (right := 80)
    partitionGroup093_leaf10 partitionGroup093_leaf11))))

end Elkies28.FinalProof
