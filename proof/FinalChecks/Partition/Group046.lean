import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup046_leaf00 : FlatLead.scan partitionIndexCheck 44160 80 = true := by
  decide +kernel

private theorem partitionGroup046_leaf01 : FlatLead.scan partitionIndexCheck 44240 80 = true := by
  decide +kernel

private theorem partitionGroup046_leaf02 : FlatLead.scan partitionIndexCheck 44320 80 = true := by
  decide +kernel

private theorem partitionGroup046_leaf03 : FlatLead.scan partitionIndexCheck 44400 80 = true := by
  decide +kernel

private theorem partitionGroup046_leaf04 : FlatLead.scan partitionIndexCheck 44480 80 = true := by
  decide +kernel

private theorem partitionGroup046_leaf05 : FlatLead.scan partitionIndexCheck 44560 80 = true := by
  decide +kernel

private theorem partitionGroup046_leaf06 : FlatLead.scan partitionIndexCheck 44640 80 = true := by
  decide +kernel

private theorem partitionGroup046_leaf07 : FlatLead.scan partitionIndexCheck 44720 80 = true := by
  decide +kernel

private theorem partitionGroup046_leaf08 : FlatLead.scan partitionIndexCheck 44800 80 = true := by
  decide +kernel

private theorem partitionGroup046_leaf09 : FlatLead.scan partitionIndexCheck 44880 80 = true := by
  decide +kernel

private theorem partitionGroup046_leaf10 : FlatLead.scan partitionIndexCheck 44960 80 = true := by
  decide +kernel

private theorem partitionGroup046_leaf11 : FlatLead.scan partitionIndexCheck 45040 80 = true := by
  decide +kernel

theorem partitionGroup046 : FlatLead.scan partitionIndexCheck 44160 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 44160) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 44160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 44160) (left := 80) (right := 160)
    partitionGroup046_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 44240) (left := 80) (right := 80)
    partitionGroup046_leaf01 partitionGroup046_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 44400) (left := 80) (right := 160)
    partitionGroup046_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 44480) (left := 80) (right := 80)
    partitionGroup046_leaf04 partitionGroup046_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 44640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 44640) (left := 80) (right := 160)
    partitionGroup046_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 44720) (left := 80) (right := 80)
    partitionGroup046_leaf07 partitionGroup046_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 44880) (left := 80) (right := 160)
    partitionGroup046_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 44960) (left := 80) (right := 80)
    partitionGroup046_leaf10 partitionGroup046_leaf11))))

end Elkies28.FinalProof
