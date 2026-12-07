import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup020_leaf00 : FlatLead.scan partitionIndexCheck 19200 80 = true := by
  decide +kernel

private theorem partitionGroup020_leaf01 : FlatLead.scan partitionIndexCheck 19280 80 = true := by
  decide +kernel

private theorem partitionGroup020_leaf02 : FlatLead.scan partitionIndexCheck 19360 80 = true := by
  decide +kernel

private theorem partitionGroup020_leaf03 : FlatLead.scan partitionIndexCheck 19440 80 = true := by
  decide +kernel

private theorem partitionGroup020_leaf04 : FlatLead.scan partitionIndexCheck 19520 80 = true := by
  decide +kernel

private theorem partitionGroup020_leaf05 : FlatLead.scan partitionIndexCheck 19600 80 = true := by
  decide +kernel

private theorem partitionGroup020_leaf06 : FlatLead.scan partitionIndexCheck 19680 80 = true := by
  decide +kernel

private theorem partitionGroup020_leaf07 : FlatLead.scan partitionIndexCheck 19760 80 = true := by
  decide +kernel

private theorem partitionGroup020_leaf08 : FlatLead.scan partitionIndexCheck 19840 80 = true := by
  decide +kernel

private theorem partitionGroup020_leaf09 : FlatLead.scan partitionIndexCheck 19920 80 = true := by
  decide +kernel

private theorem partitionGroup020_leaf10 : FlatLead.scan partitionIndexCheck 20000 80 = true := by
  decide +kernel

private theorem partitionGroup020_leaf11 : FlatLead.scan partitionIndexCheck 20080 80 = true := by
  decide +kernel

theorem partitionGroup020 : FlatLead.scan partitionIndexCheck 19200 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 19200) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 19200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 19200) (left := 80) (right := 160)
    partitionGroup020_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 19280) (left := 80) (right := 80)
    partitionGroup020_leaf01 partitionGroup020_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 19440) (left := 80) (right := 160)
    partitionGroup020_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 19520) (left := 80) (right := 80)
    partitionGroup020_leaf04 partitionGroup020_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 19680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 19680) (left := 80) (right := 160)
    partitionGroup020_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 19760) (left := 80) (right := 80)
    partitionGroup020_leaf07 partitionGroup020_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 19920) (left := 80) (right := 160)
    partitionGroup020_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 20000) (left := 80) (right := 80)
    partitionGroup020_leaf10 partitionGroup020_leaf11))))

end Elkies28.FinalProof
