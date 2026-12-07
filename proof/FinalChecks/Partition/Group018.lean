import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup018_leaf00 : FlatLead.scan partitionIndexCheck 17280 80 = true := by
  decide +kernel

private theorem partitionGroup018_leaf01 : FlatLead.scan partitionIndexCheck 17360 80 = true := by
  decide +kernel

private theorem partitionGroup018_leaf02 : FlatLead.scan partitionIndexCheck 17440 80 = true := by
  decide +kernel

private theorem partitionGroup018_leaf03 : FlatLead.scan partitionIndexCheck 17520 80 = true := by
  decide +kernel

private theorem partitionGroup018_leaf04 : FlatLead.scan partitionIndexCheck 17600 80 = true := by
  decide +kernel

private theorem partitionGroup018_leaf05 : FlatLead.scan partitionIndexCheck 17680 80 = true := by
  decide +kernel

private theorem partitionGroup018_leaf06 : FlatLead.scan partitionIndexCheck 17760 80 = true := by
  decide +kernel

private theorem partitionGroup018_leaf07 : FlatLead.scan partitionIndexCheck 17840 80 = true := by
  decide +kernel

private theorem partitionGroup018_leaf08 : FlatLead.scan partitionIndexCheck 17920 80 = true := by
  decide +kernel

private theorem partitionGroup018_leaf09 : FlatLead.scan partitionIndexCheck 18000 80 = true := by
  decide +kernel

private theorem partitionGroup018_leaf10 : FlatLead.scan partitionIndexCheck 18080 80 = true := by
  decide +kernel

private theorem partitionGroup018_leaf11 : FlatLead.scan partitionIndexCheck 18160 80 = true := by
  decide +kernel

theorem partitionGroup018 : FlatLead.scan partitionIndexCheck 17280 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 17280) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 17280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 17280) (left := 80) (right := 160)
    partitionGroup018_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 17360) (left := 80) (right := 80)
    partitionGroup018_leaf01 partitionGroup018_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 17520) (left := 80) (right := 160)
    partitionGroup018_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 17600) (left := 80) (right := 80)
    partitionGroup018_leaf04 partitionGroup018_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 17760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 17760) (left := 80) (right := 160)
    partitionGroup018_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 17840) (left := 80) (right := 80)
    partitionGroup018_leaf07 partitionGroup018_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 18000) (left := 80) (right := 160)
    partitionGroup018_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 18080) (left := 80) (right := 80)
    partitionGroup018_leaf10 partitionGroup018_leaf11))))

end Elkies28.FinalProof
