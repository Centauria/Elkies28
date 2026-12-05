import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup036_leaf00 : FlatLead.scan partitionIndexCheck 34560 80 = true := by
  decide +kernel

private theorem partitionGroup036_leaf01 : FlatLead.scan partitionIndexCheck 34640 80 = true := by
  decide +kernel

private theorem partitionGroup036_leaf02 : FlatLead.scan partitionIndexCheck 34720 80 = true := by
  decide +kernel

private theorem partitionGroup036_leaf03 : FlatLead.scan partitionIndexCheck 34800 80 = true := by
  decide +kernel

private theorem partitionGroup036_leaf04 : FlatLead.scan partitionIndexCheck 34880 80 = true := by
  decide +kernel

private theorem partitionGroup036_leaf05 : FlatLead.scan partitionIndexCheck 34960 80 = true := by
  decide +kernel

private theorem partitionGroup036_leaf06 : FlatLead.scan partitionIndexCheck 35040 80 = true := by
  decide +kernel

private theorem partitionGroup036_leaf07 : FlatLead.scan partitionIndexCheck 35120 80 = true := by
  decide +kernel

private theorem partitionGroup036_leaf08 : FlatLead.scan partitionIndexCheck 35200 80 = true := by
  decide +kernel

private theorem partitionGroup036_leaf09 : FlatLead.scan partitionIndexCheck 35280 80 = true := by
  decide +kernel

private theorem partitionGroup036_leaf10 : FlatLead.scan partitionIndexCheck 35360 80 = true := by
  decide +kernel

private theorem partitionGroup036_leaf11 : FlatLead.scan partitionIndexCheck 35440 80 = true := by
  decide +kernel

theorem partitionGroup036 : FlatLead.scan partitionIndexCheck 34560 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 34560) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 34560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 34560) (left := 80) (right := 160)
    partitionGroup036_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 34640) (left := 80) (right := 80)
    partitionGroup036_leaf01 partitionGroup036_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 34800) (left := 80) (right := 160)
    partitionGroup036_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 34880) (left := 80) (right := 80)
    partitionGroup036_leaf04 partitionGroup036_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 35040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 35040) (left := 80) (right := 160)
    partitionGroup036_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 35120) (left := 80) (right := 80)
    partitionGroup036_leaf07 partitionGroup036_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 35280) (left := 80) (right := 160)
    partitionGroup036_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 35360) (left := 80) (right := 80)
    partitionGroup036_leaf10 partitionGroup036_leaf11))))

end Elkies28.FinalProof
