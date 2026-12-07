import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup030_leaf00 : FlatLead.scan partitionIndexCheck 28800 80 = true := by
  decide +kernel

private theorem partitionGroup030_leaf01 : FlatLead.scan partitionIndexCheck 28880 80 = true := by
  decide +kernel

private theorem partitionGroup030_leaf02 : FlatLead.scan partitionIndexCheck 28960 80 = true := by
  decide +kernel

private theorem partitionGroup030_leaf03 : FlatLead.scan partitionIndexCheck 29040 80 = true := by
  decide +kernel

private theorem partitionGroup030_leaf04 : FlatLead.scan partitionIndexCheck 29120 80 = true := by
  decide +kernel

private theorem partitionGroup030_leaf05 : FlatLead.scan partitionIndexCheck 29200 80 = true := by
  decide +kernel

private theorem partitionGroup030_leaf06 : FlatLead.scan partitionIndexCheck 29280 80 = true := by
  decide +kernel

private theorem partitionGroup030_leaf07 : FlatLead.scan partitionIndexCheck 29360 80 = true := by
  decide +kernel

private theorem partitionGroup030_leaf08 : FlatLead.scan partitionIndexCheck 29440 80 = true := by
  decide +kernel

private theorem partitionGroup030_leaf09 : FlatLead.scan partitionIndexCheck 29520 80 = true := by
  decide +kernel

private theorem partitionGroup030_leaf10 : FlatLead.scan partitionIndexCheck 29600 80 = true := by
  decide +kernel

private theorem partitionGroup030_leaf11 : FlatLead.scan partitionIndexCheck 29680 80 = true := by
  decide +kernel

theorem partitionGroup030 : FlatLead.scan partitionIndexCheck 28800 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 28800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 28800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 28800) (left := 80) (right := 160)
    partitionGroup030_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 28880) (left := 80) (right := 80)
    partitionGroup030_leaf01 partitionGroup030_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 29040) (left := 80) (right := 160)
    partitionGroup030_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 29120) (left := 80) (right := 80)
    partitionGroup030_leaf04 partitionGroup030_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 29280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 29280) (left := 80) (right := 160)
    partitionGroup030_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 29360) (left := 80) (right := 80)
    partitionGroup030_leaf07 partitionGroup030_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 29520) (left := 80) (right := 160)
    partitionGroup030_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 29600) (left := 80) (right := 80)
    partitionGroup030_leaf10 partitionGroup030_leaf11))))

end Elkies28.FinalProof
