import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup060_leaf00 : FlatLead.scan partitionIndexCheck 57600 80 = true := by
  decide +kernel

private theorem partitionGroup060_leaf01 : FlatLead.scan partitionIndexCheck 57680 80 = true := by
  decide +kernel

private theorem partitionGroup060_leaf02 : FlatLead.scan partitionIndexCheck 57760 80 = true := by
  decide +kernel

private theorem partitionGroup060_leaf03 : FlatLead.scan partitionIndexCheck 57840 80 = true := by
  decide +kernel

private theorem partitionGroup060_leaf04 : FlatLead.scan partitionIndexCheck 57920 80 = true := by
  decide +kernel

private theorem partitionGroup060_leaf05 : FlatLead.scan partitionIndexCheck 58000 80 = true := by
  decide +kernel

private theorem partitionGroup060_leaf06 : FlatLead.scan partitionIndexCheck 58080 80 = true := by
  decide +kernel

private theorem partitionGroup060_leaf07 : FlatLead.scan partitionIndexCheck 58160 80 = true := by
  decide +kernel

private theorem partitionGroup060_leaf08 : FlatLead.scan partitionIndexCheck 58240 80 = true := by
  decide +kernel

private theorem partitionGroup060_leaf09 : FlatLead.scan partitionIndexCheck 58320 80 = true := by
  decide +kernel

private theorem partitionGroup060_leaf10 : FlatLead.scan partitionIndexCheck 58400 80 = true := by
  decide +kernel

private theorem partitionGroup060_leaf11 : FlatLead.scan partitionIndexCheck 58480 80 = true := by
  decide +kernel

theorem partitionGroup060 : FlatLead.scan partitionIndexCheck 57600 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 57600) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 57600) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 57600) (left := 80) (right := 160)
    partitionGroup060_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 57680) (left := 80) (right := 80)
    partitionGroup060_leaf01 partitionGroup060_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 57840) (left := 80) (right := 160)
    partitionGroup060_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 57920) (left := 80) (right := 80)
    partitionGroup060_leaf04 partitionGroup060_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 58080) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 58080) (left := 80) (right := 160)
    partitionGroup060_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 58160) (left := 80) (right := 80)
    partitionGroup060_leaf07 partitionGroup060_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 58320) (left := 80) (right := 160)
    partitionGroup060_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 58400) (left := 80) (right := 80)
    partitionGroup060_leaf10 partitionGroup060_leaf11))))

end Elkies28.FinalProof
