import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup034_leaf00 : FlatLead.scan partitionIndexCheck 32640 80 = true := by
  decide +kernel

private theorem partitionGroup034_leaf01 : FlatLead.scan partitionIndexCheck 32720 80 = true := by
  decide +kernel

private theorem partitionGroup034_leaf02 : FlatLead.scan partitionIndexCheck 32800 80 = true := by
  decide +kernel

private theorem partitionGroup034_leaf03 : FlatLead.scan partitionIndexCheck 32880 80 = true := by
  decide +kernel

private theorem partitionGroup034_leaf04 : FlatLead.scan partitionIndexCheck 32960 80 = true := by
  decide +kernel

private theorem partitionGroup034_leaf05 : FlatLead.scan partitionIndexCheck 33040 80 = true := by
  decide +kernel

private theorem partitionGroup034_leaf06 : FlatLead.scan partitionIndexCheck 33120 80 = true := by
  decide +kernel

private theorem partitionGroup034_leaf07 : FlatLead.scan partitionIndexCheck 33200 80 = true := by
  decide +kernel

private theorem partitionGroup034_leaf08 : FlatLead.scan partitionIndexCheck 33280 80 = true := by
  decide +kernel

private theorem partitionGroup034_leaf09 : FlatLead.scan partitionIndexCheck 33360 80 = true := by
  decide +kernel

private theorem partitionGroup034_leaf10 : FlatLead.scan partitionIndexCheck 33440 80 = true := by
  decide +kernel

private theorem partitionGroup034_leaf11 : FlatLead.scan partitionIndexCheck 33520 80 = true := by
  decide +kernel

theorem partitionGroup034 : FlatLead.scan partitionIndexCheck 32640 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 32640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 32640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 32640) (left := 80) (right := 160)
    partitionGroup034_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 32720) (left := 80) (right := 80)
    partitionGroup034_leaf01 partitionGroup034_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 32880) (left := 80) (right := 160)
    partitionGroup034_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 32960) (left := 80) (right := 80)
    partitionGroup034_leaf04 partitionGroup034_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 33120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 33120) (left := 80) (right := 160)
    partitionGroup034_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 33200) (left := 80) (right := 80)
    partitionGroup034_leaf07 partitionGroup034_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 33360) (left := 80) (right := 160)
    partitionGroup034_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 33440) (left := 80) (right := 80)
    partitionGroup034_leaf10 partitionGroup034_leaf11))))

end Elkies28.FinalProof
