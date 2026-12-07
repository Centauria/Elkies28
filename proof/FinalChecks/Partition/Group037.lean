import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup037_leaf00 : FlatLead.scan partitionIndexCheck 35520 80 = true := by
  decide +kernel

private theorem partitionGroup037_leaf01 : FlatLead.scan partitionIndexCheck 35600 80 = true := by
  decide +kernel

private theorem partitionGroup037_leaf02 : FlatLead.scan partitionIndexCheck 35680 80 = true := by
  decide +kernel

private theorem partitionGroup037_leaf03 : FlatLead.scan partitionIndexCheck 35760 80 = true := by
  decide +kernel

private theorem partitionGroup037_leaf04 : FlatLead.scan partitionIndexCheck 35840 80 = true := by
  decide +kernel

private theorem partitionGroup037_leaf05 : FlatLead.scan partitionIndexCheck 35920 80 = true := by
  decide +kernel

private theorem partitionGroup037_leaf06 : FlatLead.scan partitionIndexCheck 36000 80 = true := by
  decide +kernel

private theorem partitionGroup037_leaf07 : FlatLead.scan partitionIndexCheck 36080 80 = true := by
  decide +kernel

private theorem partitionGroup037_leaf08 : FlatLead.scan partitionIndexCheck 36160 80 = true := by
  decide +kernel

private theorem partitionGroup037_leaf09 : FlatLead.scan partitionIndexCheck 36240 80 = true := by
  decide +kernel

private theorem partitionGroup037_leaf10 : FlatLead.scan partitionIndexCheck 36320 80 = true := by
  decide +kernel

private theorem partitionGroup037_leaf11 : FlatLead.scan partitionIndexCheck 36400 80 = true := by
  decide +kernel

theorem partitionGroup037 : FlatLead.scan partitionIndexCheck 35520 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 35520) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 35520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 35520) (left := 80) (right := 160)
    partitionGroup037_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 35600) (left := 80) (right := 80)
    partitionGroup037_leaf01 partitionGroup037_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 35760) (left := 80) (right := 160)
    partitionGroup037_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 35840) (left := 80) (right := 80)
    partitionGroup037_leaf04 partitionGroup037_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 36000) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 36000) (left := 80) (right := 160)
    partitionGroup037_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 36080) (left := 80) (right := 80)
    partitionGroup037_leaf07 partitionGroup037_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 36240) (left := 80) (right := 160)
    partitionGroup037_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 36320) (left := 80) (right := 80)
    partitionGroup037_leaf10 partitionGroup037_leaf11))))

end Elkies28.FinalProof
