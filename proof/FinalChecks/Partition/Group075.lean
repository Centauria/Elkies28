import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup075_leaf00 : FlatLead.scan partitionIndexCheck 72000 80 = true := by
  decide +kernel

private theorem partitionGroup075_leaf01 : FlatLead.scan partitionIndexCheck 72080 80 = true := by
  decide +kernel

private theorem partitionGroup075_leaf02 : FlatLead.scan partitionIndexCheck 72160 80 = true := by
  decide +kernel

private theorem partitionGroup075_leaf03 : FlatLead.scan partitionIndexCheck 72240 80 = true := by
  decide +kernel

private theorem partitionGroup075_leaf04 : FlatLead.scan partitionIndexCheck 72320 80 = true := by
  decide +kernel

private theorem partitionGroup075_leaf05 : FlatLead.scan partitionIndexCheck 72400 80 = true := by
  decide +kernel

private theorem partitionGroup075_leaf06 : FlatLead.scan partitionIndexCheck 72480 80 = true := by
  decide +kernel

private theorem partitionGroup075_leaf07 : FlatLead.scan partitionIndexCheck 72560 80 = true := by
  decide +kernel

private theorem partitionGroup075_leaf08 : FlatLead.scan partitionIndexCheck 72640 80 = true := by
  decide +kernel

private theorem partitionGroup075_leaf09 : FlatLead.scan partitionIndexCheck 72720 80 = true := by
  decide +kernel

private theorem partitionGroup075_leaf10 : FlatLead.scan partitionIndexCheck 72800 80 = true := by
  decide +kernel

private theorem partitionGroup075_leaf11 : FlatLead.scan partitionIndexCheck 72880 80 = true := by
  decide +kernel

theorem partitionGroup075 : FlatLead.scan partitionIndexCheck 72000 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 72000) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 72000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 72000) (left := 80) (right := 160)
    partitionGroup075_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 72080) (left := 80) (right := 80)
    partitionGroup075_leaf01 partitionGroup075_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 72240) (left := 80) (right := 160)
    partitionGroup075_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 72320) (left := 80) (right := 80)
    partitionGroup075_leaf04 partitionGroup075_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 72480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 72480) (left := 80) (right := 160)
    partitionGroup075_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 72560) (left := 80) (right := 80)
    partitionGroup075_leaf07 partitionGroup075_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 72720) (left := 80) (right := 160)
    partitionGroup075_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 72800) (left := 80) (right := 80)
    partitionGroup075_leaf10 partitionGroup075_leaf11))))

end Elkies28.FinalProof
