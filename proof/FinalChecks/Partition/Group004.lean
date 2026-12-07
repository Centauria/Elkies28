import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup004_leaf00 : FlatLead.scan partitionIndexCheck 3840 80 = true := by
  decide +kernel

private theorem partitionGroup004_leaf01 : FlatLead.scan partitionIndexCheck 3920 80 = true := by
  decide +kernel

private theorem partitionGroup004_leaf02 : FlatLead.scan partitionIndexCheck 4000 80 = true := by
  decide +kernel

private theorem partitionGroup004_leaf03 : FlatLead.scan partitionIndexCheck 4080 80 = true := by
  decide +kernel

private theorem partitionGroup004_leaf04 : FlatLead.scan partitionIndexCheck 4160 80 = true := by
  decide +kernel

private theorem partitionGroup004_leaf05 : FlatLead.scan partitionIndexCheck 4240 80 = true := by
  decide +kernel

private theorem partitionGroup004_leaf06 : FlatLead.scan partitionIndexCheck 4320 80 = true := by
  decide +kernel

private theorem partitionGroup004_leaf07 : FlatLead.scan partitionIndexCheck 4400 80 = true := by
  decide +kernel

private theorem partitionGroup004_leaf08 : FlatLead.scan partitionIndexCheck 4480 80 = true := by
  decide +kernel

private theorem partitionGroup004_leaf09 : FlatLead.scan partitionIndexCheck 4560 80 = true := by
  decide +kernel

private theorem partitionGroup004_leaf10 : FlatLead.scan partitionIndexCheck 4640 80 = true := by
  decide +kernel

private theorem partitionGroup004_leaf11 : FlatLead.scan partitionIndexCheck 4720 80 = true := by
  decide +kernel

theorem partitionGroup004 : FlatLead.scan partitionIndexCheck 3840 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 3840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 3840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 3840) (left := 80) (right := 160)
    partitionGroup004_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 3920) (left := 80) (right := 80)
    partitionGroup004_leaf01 partitionGroup004_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 4080) (left := 80) (right := 160)
    partitionGroup004_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 4160) (left := 80) (right := 80)
    partitionGroup004_leaf04 partitionGroup004_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 4320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 4320) (left := 80) (right := 160)
    partitionGroup004_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 4400) (left := 80) (right := 80)
    partitionGroup004_leaf07 partitionGroup004_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 4560) (left := 80) (right := 160)
    partitionGroup004_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 4640) (left := 80) (right := 80)
    partitionGroup004_leaf10 partitionGroup004_leaf11))))

end Elkies28.FinalProof
