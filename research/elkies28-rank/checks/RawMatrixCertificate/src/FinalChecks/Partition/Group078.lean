import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup078_leaf00 : FlatLead.scan partitionIndexCheck 74880 80 = true := by
  decide +kernel

private theorem partitionGroup078_leaf01 : FlatLead.scan partitionIndexCheck 74960 80 = true := by
  decide +kernel

private theorem partitionGroup078_leaf02 : FlatLead.scan partitionIndexCheck 75040 80 = true := by
  decide +kernel

private theorem partitionGroup078_leaf03 : FlatLead.scan partitionIndexCheck 75120 80 = true := by
  decide +kernel

private theorem partitionGroup078_leaf04 : FlatLead.scan partitionIndexCheck 75200 80 = true := by
  decide +kernel

private theorem partitionGroup078_leaf05 : FlatLead.scan partitionIndexCheck 75280 80 = true := by
  decide +kernel

private theorem partitionGroup078_leaf06 : FlatLead.scan partitionIndexCheck 75360 80 = true := by
  decide +kernel

private theorem partitionGroup078_leaf07 : FlatLead.scan partitionIndexCheck 75440 80 = true := by
  decide +kernel

private theorem partitionGroup078_leaf08 : FlatLead.scan partitionIndexCheck 75520 80 = true := by
  decide +kernel

private theorem partitionGroup078_leaf09 : FlatLead.scan partitionIndexCheck 75600 80 = true := by
  decide +kernel

private theorem partitionGroup078_leaf10 : FlatLead.scan partitionIndexCheck 75680 80 = true := by
  decide +kernel

private theorem partitionGroup078_leaf11 : FlatLead.scan partitionIndexCheck 75760 80 = true := by
  decide +kernel

theorem partitionGroup078 : FlatLead.scan partitionIndexCheck 74880 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 74880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 74880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 74880) (left := 80) (right := 160)
    partitionGroup078_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 74960) (left := 80) (right := 80)
    partitionGroup078_leaf01 partitionGroup078_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 75120) (left := 80) (right := 160)
    partitionGroup078_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 75200) (left := 80) (right := 80)
    partitionGroup078_leaf04 partitionGroup078_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 75360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 75360) (left := 80) (right := 160)
    partitionGroup078_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 75440) (left := 80) (right := 80)
    partitionGroup078_leaf07 partitionGroup078_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 75600) (left := 80) (right := 160)
    partitionGroup078_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 75680) (left := 80) (right := 80)
    partitionGroup078_leaf10 partitionGroup078_leaf11))))

end Elkies28.FinalProof
