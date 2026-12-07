import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup084_leaf00 : FlatLead.scan partitionIndexCheck 80640 80 = true := by
  decide +kernel

private theorem partitionGroup084_leaf01 : FlatLead.scan partitionIndexCheck 80720 80 = true := by
  decide +kernel

private theorem partitionGroup084_leaf02 : FlatLead.scan partitionIndexCheck 80800 80 = true := by
  decide +kernel

private theorem partitionGroup084_leaf03 : FlatLead.scan partitionIndexCheck 80880 80 = true := by
  decide +kernel

private theorem partitionGroup084_leaf04 : FlatLead.scan partitionIndexCheck 80960 80 = true := by
  decide +kernel

private theorem partitionGroup084_leaf05 : FlatLead.scan partitionIndexCheck 81040 80 = true := by
  decide +kernel

private theorem partitionGroup084_leaf06 : FlatLead.scan partitionIndexCheck 81120 80 = true := by
  decide +kernel

private theorem partitionGroup084_leaf07 : FlatLead.scan partitionIndexCheck 81200 80 = true := by
  decide +kernel

private theorem partitionGroup084_leaf08 : FlatLead.scan partitionIndexCheck 81280 80 = true := by
  decide +kernel

private theorem partitionGroup084_leaf09 : FlatLead.scan partitionIndexCheck 81360 80 = true := by
  decide +kernel

private theorem partitionGroup084_leaf10 : FlatLead.scan partitionIndexCheck 81440 80 = true := by
  decide +kernel

private theorem partitionGroup084_leaf11 : FlatLead.scan partitionIndexCheck 81520 80 = true := by
  decide +kernel

theorem partitionGroup084 : FlatLead.scan partitionIndexCheck 80640 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 80640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 80640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 80640) (left := 80) (right := 160)
    partitionGroup084_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 80720) (left := 80) (right := 80)
    partitionGroup084_leaf01 partitionGroup084_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 80880) (left := 80) (right := 160)
    partitionGroup084_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 80960) (left := 80) (right := 80)
    partitionGroup084_leaf04 partitionGroup084_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 81120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 81120) (left := 80) (right := 160)
    partitionGroup084_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 81200) (left := 80) (right := 80)
    partitionGroup084_leaf07 partitionGroup084_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 81360) (left := 80) (right := 160)
    partitionGroup084_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 81440) (left := 80) (right := 80)
    partitionGroup084_leaf10 partitionGroup084_leaf11))))

end Elkies28.FinalProof
