import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup016_leaf00 : FlatLead.scan partitionIndexCheck 15360 80 = true := by
  decide +kernel

private theorem partitionGroup016_leaf01 : FlatLead.scan partitionIndexCheck 15440 80 = true := by
  decide +kernel

private theorem partitionGroup016_leaf02 : FlatLead.scan partitionIndexCheck 15520 80 = true := by
  decide +kernel

private theorem partitionGroup016_leaf03 : FlatLead.scan partitionIndexCheck 15600 80 = true := by
  decide +kernel

private theorem partitionGroup016_leaf04 : FlatLead.scan partitionIndexCheck 15680 80 = true := by
  decide +kernel

private theorem partitionGroup016_leaf05 : FlatLead.scan partitionIndexCheck 15760 80 = true := by
  decide +kernel

private theorem partitionGroup016_leaf06 : FlatLead.scan partitionIndexCheck 15840 80 = true := by
  decide +kernel

private theorem partitionGroup016_leaf07 : FlatLead.scan partitionIndexCheck 15920 80 = true := by
  decide +kernel

private theorem partitionGroup016_leaf08 : FlatLead.scan partitionIndexCheck 16000 80 = true := by
  decide +kernel

private theorem partitionGroup016_leaf09 : FlatLead.scan partitionIndexCheck 16080 80 = true := by
  decide +kernel

private theorem partitionGroup016_leaf10 : FlatLead.scan partitionIndexCheck 16160 80 = true := by
  decide +kernel

private theorem partitionGroup016_leaf11 : FlatLead.scan partitionIndexCheck 16240 80 = true := by
  decide +kernel

theorem partitionGroup016 : FlatLead.scan partitionIndexCheck 15360 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 15360) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 15360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 15360) (left := 80) (right := 160)
    partitionGroup016_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 15440) (left := 80) (right := 80)
    partitionGroup016_leaf01 partitionGroup016_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 15600) (left := 80) (right := 160)
    partitionGroup016_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 15680) (left := 80) (right := 80)
    partitionGroup016_leaf04 partitionGroup016_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 15840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 15840) (left := 80) (right := 160)
    partitionGroup016_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 15920) (left := 80) (right := 80)
    partitionGroup016_leaf07 partitionGroup016_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 16080) (left := 80) (right := 160)
    partitionGroup016_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 16160) (left := 80) (right := 80)
    partitionGroup016_leaf10 partitionGroup016_leaf11))))

end Elkies28.FinalProof
