import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup045_leaf00 : FlatLead.scan partitionIndexCheck 43200 80 = true := by
  decide +kernel

private theorem partitionGroup045_leaf01 : FlatLead.scan partitionIndexCheck 43280 80 = true := by
  decide +kernel

private theorem partitionGroup045_leaf02 : FlatLead.scan partitionIndexCheck 43360 80 = true := by
  decide +kernel

private theorem partitionGroup045_leaf03 : FlatLead.scan partitionIndexCheck 43440 80 = true := by
  decide +kernel

private theorem partitionGroup045_leaf04 : FlatLead.scan partitionIndexCheck 43520 80 = true := by
  decide +kernel

private theorem partitionGroup045_leaf05 : FlatLead.scan partitionIndexCheck 43600 80 = true := by
  decide +kernel

private theorem partitionGroup045_leaf06 : FlatLead.scan partitionIndexCheck 43680 80 = true := by
  decide +kernel

private theorem partitionGroup045_leaf07 : FlatLead.scan partitionIndexCheck 43760 80 = true := by
  decide +kernel

private theorem partitionGroup045_leaf08 : FlatLead.scan partitionIndexCheck 43840 80 = true := by
  decide +kernel

private theorem partitionGroup045_leaf09 : FlatLead.scan partitionIndexCheck 43920 80 = true := by
  decide +kernel

private theorem partitionGroup045_leaf10 : FlatLead.scan partitionIndexCheck 44000 80 = true := by
  decide +kernel

private theorem partitionGroup045_leaf11 : FlatLead.scan partitionIndexCheck 44080 80 = true := by
  decide +kernel

theorem partitionGroup045 : FlatLead.scan partitionIndexCheck 43200 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 43200) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 43200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 43200) (left := 80) (right := 160)
    partitionGroup045_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 43280) (left := 80) (right := 80)
    partitionGroup045_leaf01 partitionGroup045_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 43440) (left := 80) (right := 160)
    partitionGroup045_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 43520) (left := 80) (right := 80)
    partitionGroup045_leaf04 partitionGroup045_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 43680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 43680) (left := 80) (right := 160)
    partitionGroup045_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 43760) (left := 80) (right := 80)
    partitionGroup045_leaf07 partitionGroup045_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 43920) (left := 80) (right := 160)
    partitionGroup045_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 44000) (left := 80) (right := 80)
    partitionGroup045_leaf10 partitionGroup045_leaf11))))

end Elkies28.FinalProof
