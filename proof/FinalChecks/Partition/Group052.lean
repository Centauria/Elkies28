import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup052_leaf00 : FlatLead.scan partitionIndexCheck 49920 80 = true := by
  decide +kernel

private theorem partitionGroup052_leaf01 : FlatLead.scan partitionIndexCheck 50000 80 = true := by
  decide +kernel

private theorem partitionGroup052_leaf02 : FlatLead.scan partitionIndexCheck 50080 80 = true := by
  decide +kernel

private theorem partitionGroup052_leaf03 : FlatLead.scan partitionIndexCheck 50160 80 = true := by
  decide +kernel

private theorem partitionGroup052_leaf04 : FlatLead.scan partitionIndexCheck 50240 80 = true := by
  decide +kernel

private theorem partitionGroup052_leaf05 : FlatLead.scan partitionIndexCheck 50320 80 = true := by
  decide +kernel

private theorem partitionGroup052_leaf06 : FlatLead.scan partitionIndexCheck 50400 80 = true := by
  decide +kernel

private theorem partitionGroup052_leaf07 : FlatLead.scan partitionIndexCheck 50480 80 = true := by
  decide +kernel

private theorem partitionGroup052_leaf08 : FlatLead.scan partitionIndexCheck 50560 80 = true := by
  decide +kernel

private theorem partitionGroup052_leaf09 : FlatLead.scan partitionIndexCheck 50640 80 = true := by
  decide +kernel

private theorem partitionGroup052_leaf10 : FlatLead.scan partitionIndexCheck 50720 80 = true := by
  decide +kernel

private theorem partitionGroup052_leaf11 : FlatLead.scan partitionIndexCheck 50800 80 = true := by
  decide +kernel

theorem partitionGroup052 : FlatLead.scan partitionIndexCheck 49920 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 49920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 49920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 49920) (left := 80) (right := 160)
    partitionGroup052_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 50000) (left := 80) (right := 80)
    partitionGroup052_leaf01 partitionGroup052_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 50160) (left := 80) (right := 160)
    partitionGroup052_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 50240) (left := 80) (right := 80)
    partitionGroup052_leaf04 partitionGroup052_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 50400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 50400) (left := 80) (right := 160)
    partitionGroup052_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 50480) (left := 80) (right := 80)
    partitionGroup052_leaf07 partitionGroup052_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 50640) (left := 80) (right := 160)
    partitionGroup052_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 50720) (left := 80) (right := 80)
    partitionGroup052_leaf10 partitionGroup052_leaf11))))

end Elkies28.FinalProof
