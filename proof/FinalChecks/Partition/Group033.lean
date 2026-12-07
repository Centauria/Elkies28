import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup033_leaf00 : FlatLead.scan partitionIndexCheck 31680 80 = true := by
  decide +kernel

private theorem partitionGroup033_leaf01 : FlatLead.scan partitionIndexCheck 31760 80 = true := by
  decide +kernel

private theorem partitionGroup033_leaf02 : FlatLead.scan partitionIndexCheck 31840 80 = true := by
  decide +kernel

private theorem partitionGroup033_leaf03 : FlatLead.scan partitionIndexCheck 31920 80 = true := by
  decide +kernel

private theorem partitionGroup033_leaf04 : FlatLead.scan partitionIndexCheck 32000 80 = true := by
  decide +kernel

private theorem partitionGroup033_leaf05 : FlatLead.scan partitionIndexCheck 32080 80 = true := by
  decide +kernel

private theorem partitionGroup033_leaf06 : FlatLead.scan partitionIndexCheck 32160 80 = true := by
  decide +kernel

private theorem partitionGroup033_leaf07 : FlatLead.scan partitionIndexCheck 32240 80 = true := by
  decide +kernel

private theorem partitionGroup033_leaf08 : FlatLead.scan partitionIndexCheck 32320 80 = true := by
  decide +kernel

private theorem partitionGroup033_leaf09 : FlatLead.scan partitionIndexCheck 32400 80 = true := by
  decide +kernel

private theorem partitionGroup033_leaf10 : FlatLead.scan partitionIndexCheck 32480 80 = true := by
  decide +kernel

private theorem partitionGroup033_leaf11 : FlatLead.scan partitionIndexCheck 32560 80 = true := by
  decide +kernel

theorem partitionGroup033 : FlatLead.scan partitionIndexCheck 31680 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 31680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 31680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 31680) (left := 80) (right := 160)
    partitionGroup033_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 31760) (left := 80) (right := 80)
    partitionGroup033_leaf01 partitionGroup033_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 31920) (left := 80) (right := 160)
    partitionGroup033_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 32000) (left := 80) (right := 80)
    partitionGroup033_leaf04 partitionGroup033_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 32160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 32160) (left := 80) (right := 160)
    partitionGroup033_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 32240) (left := 80) (right := 80)
    partitionGroup033_leaf07 partitionGroup033_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 32400) (left := 80) (right := 160)
    partitionGroup033_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 32480) (left := 80) (right := 80)
    partitionGroup033_leaf10 partitionGroup033_leaf11))))

end Elkies28.FinalProof
