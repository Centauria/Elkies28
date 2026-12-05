import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup002_leaf00 : FlatLead.scan partitionIndexCheck 1920 80 = true := by
  decide +kernel

private theorem partitionGroup002_leaf01 : FlatLead.scan partitionIndexCheck 2000 80 = true := by
  decide +kernel

private theorem partitionGroup002_leaf02 : FlatLead.scan partitionIndexCheck 2080 80 = true := by
  decide +kernel

private theorem partitionGroup002_leaf03 : FlatLead.scan partitionIndexCheck 2160 80 = true := by
  decide +kernel

private theorem partitionGroup002_leaf04 : FlatLead.scan partitionIndexCheck 2240 80 = true := by
  decide +kernel

private theorem partitionGroup002_leaf05 : FlatLead.scan partitionIndexCheck 2320 80 = true := by
  decide +kernel

private theorem partitionGroup002_leaf06 : FlatLead.scan partitionIndexCheck 2400 80 = true := by
  decide +kernel

private theorem partitionGroup002_leaf07 : FlatLead.scan partitionIndexCheck 2480 80 = true := by
  decide +kernel

private theorem partitionGroup002_leaf08 : FlatLead.scan partitionIndexCheck 2560 80 = true := by
  decide +kernel

private theorem partitionGroup002_leaf09 : FlatLead.scan partitionIndexCheck 2640 80 = true := by
  decide +kernel

private theorem partitionGroup002_leaf10 : FlatLead.scan partitionIndexCheck 2720 80 = true := by
  decide +kernel

private theorem partitionGroup002_leaf11 : FlatLead.scan partitionIndexCheck 2800 80 = true := by
  decide +kernel

theorem partitionGroup002 : FlatLead.scan partitionIndexCheck 1920 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 1920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 1920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 1920) (left := 80) (right := 160)
    partitionGroup002_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 2000) (left := 80) (right := 80)
    partitionGroup002_leaf01 partitionGroup002_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 2160) (left := 80) (right := 160)
    partitionGroup002_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 2240) (left := 80) (right := 80)
    partitionGroup002_leaf04 partitionGroup002_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 2400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 2400) (left := 80) (right := 160)
    partitionGroup002_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 2480) (left := 80) (right := 80)
    partitionGroup002_leaf07 partitionGroup002_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 2640) (left := 80) (right := 160)
    partitionGroup002_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 2720) (left := 80) (right := 80)
    partitionGroup002_leaf10 partitionGroup002_leaf11))))

end Elkies28.FinalProof
