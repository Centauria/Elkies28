import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup001_leaf00 : FlatLead.scan partitionIndexCheck 960 80 = true := by
  decide +kernel

private theorem partitionGroup001_leaf01 : FlatLead.scan partitionIndexCheck 1040 80 = true := by
  decide +kernel

private theorem partitionGroup001_leaf02 : FlatLead.scan partitionIndexCheck 1120 80 = true := by
  decide +kernel

private theorem partitionGroup001_leaf03 : FlatLead.scan partitionIndexCheck 1200 80 = true := by
  decide +kernel

private theorem partitionGroup001_leaf04 : FlatLead.scan partitionIndexCheck 1280 80 = true := by
  decide +kernel

private theorem partitionGroup001_leaf05 : FlatLead.scan partitionIndexCheck 1360 80 = true := by
  decide +kernel

private theorem partitionGroup001_leaf06 : FlatLead.scan partitionIndexCheck 1440 80 = true := by
  decide +kernel

private theorem partitionGroup001_leaf07 : FlatLead.scan partitionIndexCheck 1520 80 = true := by
  decide +kernel

private theorem partitionGroup001_leaf08 : FlatLead.scan partitionIndexCheck 1600 80 = true := by
  decide +kernel

private theorem partitionGroup001_leaf09 : FlatLead.scan partitionIndexCheck 1680 80 = true := by
  decide +kernel

private theorem partitionGroup001_leaf10 : FlatLead.scan partitionIndexCheck 1760 80 = true := by
  decide +kernel

private theorem partitionGroup001_leaf11 : FlatLead.scan partitionIndexCheck 1840 80 = true := by
  decide +kernel

theorem partitionGroup001 : FlatLead.scan partitionIndexCheck 960 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 960) (left := 80) (right := 160)
    partitionGroup001_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 1040) (left := 80) (right := 80)
    partitionGroup001_leaf01 partitionGroup001_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 1200) (left := 80) (right := 160)
    partitionGroup001_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 1280) (left := 80) (right := 80)
    partitionGroup001_leaf04 partitionGroup001_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 1440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 1440) (left := 80) (right := 160)
    partitionGroup001_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 1520) (left := 80) (right := 80)
    partitionGroup001_leaf07 partitionGroup001_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 1680) (left := 80) (right := 160)
    partitionGroup001_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 1760) (left := 80) (right := 80)
    partitionGroup001_leaf10 partitionGroup001_leaf11))))

end Elkies28.FinalProof
