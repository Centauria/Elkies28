import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup066_leaf00 : FlatLead.scan partitionIndexCheck 63360 80 = true := by
  decide +kernel

private theorem partitionGroup066_leaf01 : FlatLead.scan partitionIndexCheck 63440 80 = true := by
  decide +kernel

private theorem partitionGroup066_leaf02 : FlatLead.scan partitionIndexCheck 63520 80 = true := by
  decide +kernel

private theorem partitionGroup066_leaf03 : FlatLead.scan partitionIndexCheck 63600 80 = true := by
  decide +kernel

private theorem partitionGroup066_leaf04 : FlatLead.scan partitionIndexCheck 63680 80 = true := by
  decide +kernel

private theorem partitionGroup066_leaf05 : FlatLead.scan partitionIndexCheck 63760 80 = true := by
  decide +kernel

private theorem partitionGroup066_leaf06 : FlatLead.scan partitionIndexCheck 63840 80 = true := by
  decide +kernel

private theorem partitionGroup066_leaf07 : FlatLead.scan partitionIndexCheck 63920 80 = true := by
  decide +kernel

private theorem partitionGroup066_leaf08 : FlatLead.scan partitionIndexCheck 64000 80 = true := by
  decide +kernel

private theorem partitionGroup066_leaf09 : FlatLead.scan partitionIndexCheck 64080 80 = true := by
  decide +kernel

private theorem partitionGroup066_leaf10 : FlatLead.scan partitionIndexCheck 64160 80 = true := by
  decide +kernel

private theorem partitionGroup066_leaf11 : FlatLead.scan partitionIndexCheck 64240 80 = true := by
  decide +kernel

theorem partitionGroup066 : FlatLead.scan partitionIndexCheck 63360 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 63360) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 63360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 63360) (left := 80) (right := 160)
    partitionGroup066_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 63440) (left := 80) (right := 80)
    partitionGroup066_leaf01 partitionGroup066_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 63600) (left := 80) (right := 160)
    partitionGroup066_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 63680) (left := 80) (right := 80)
    partitionGroup066_leaf04 partitionGroup066_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 63840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 63840) (left := 80) (right := 160)
    partitionGroup066_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 63920) (left := 80) (right := 80)
    partitionGroup066_leaf07 partitionGroup066_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 64080) (left := 80) (right := 160)
    partitionGroup066_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 64160) (left := 80) (right := 80)
    partitionGroup066_leaf10 partitionGroup066_leaf11))))

end Elkies28.FinalProof
