import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup076_leaf00 : FlatLead.scan partitionIndexCheck 72960 80 = true := by
  decide +kernel

private theorem partitionGroup076_leaf01 : FlatLead.scan partitionIndexCheck 73040 80 = true := by
  decide +kernel

private theorem partitionGroup076_leaf02 : FlatLead.scan partitionIndexCheck 73120 80 = true := by
  decide +kernel

private theorem partitionGroup076_leaf03 : FlatLead.scan partitionIndexCheck 73200 80 = true := by
  decide +kernel

private theorem partitionGroup076_leaf04 : FlatLead.scan partitionIndexCheck 73280 80 = true := by
  decide +kernel

private theorem partitionGroup076_leaf05 : FlatLead.scan partitionIndexCheck 73360 80 = true := by
  decide +kernel

private theorem partitionGroup076_leaf06 : FlatLead.scan partitionIndexCheck 73440 80 = true := by
  decide +kernel

private theorem partitionGroup076_leaf07 : FlatLead.scan partitionIndexCheck 73520 80 = true := by
  decide +kernel

private theorem partitionGroup076_leaf08 : FlatLead.scan partitionIndexCheck 73600 80 = true := by
  decide +kernel

private theorem partitionGroup076_leaf09 : FlatLead.scan partitionIndexCheck 73680 80 = true := by
  decide +kernel

private theorem partitionGroup076_leaf10 : FlatLead.scan partitionIndexCheck 73760 80 = true := by
  decide +kernel

private theorem partitionGroup076_leaf11 : FlatLead.scan partitionIndexCheck 73840 80 = true := by
  decide +kernel

theorem partitionGroup076 : FlatLead.scan partitionIndexCheck 72960 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 72960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 72960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 72960) (left := 80) (right := 160)
    partitionGroup076_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 73040) (left := 80) (right := 80)
    partitionGroup076_leaf01 partitionGroup076_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 73200) (left := 80) (right := 160)
    partitionGroup076_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 73280) (left := 80) (right := 80)
    partitionGroup076_leaf04 partitionGroup076_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 73440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 73440) (left := 80) (right := 160)
    partitionGroup076_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 73520) (left := 80) (right := 80)
    partitionGroup076_leaf07 partitionGroup076_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 73680) (left := 80) (right := 160)
    partitionGroup076_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 73760) (left := 80) (right := 80)
    partitionGroup076_leaf10 partitionGroup076_leaf11))))

end Elkies28.FinalProof
