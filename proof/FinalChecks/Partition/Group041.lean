import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup041_leaf00 : FlatLead.scan partitionIndexCheck 39360 80 = true := by
  decide +kernel

private theorem partitionGroup041_leaf01 : FlatLead.scan partitionIndexCheck 39440 80 = true := by
  decide +kernel

private theorem partitionGroup041_leaf02 : FlatLead.scan partitionIndexCheck 39520 80 = true := by
  decide +kernel

private theorem partitionGroup041_leaf03 : FlatLead.scan partitionIndexCheck 39600 80 = true := by
  decide +kernel

private theorem partitionGroup041_leaf04 : FlatLead.scan partitionIndexCheck 39680 80 = true := by
  decide +kernel

private theorem partitionGroup041_leaf05 : FlatLead.scan partitionIndexCheck 39760 80 = true := by
  decide +kernel

private theorem partitionGroup041_leaf06 : FlatLead.scan partitionIndexCheck 39840 80 = true := by
  decide +kernel

private theorem partitionGroup041_leaf07 : FlatLead.scan partitionIndexCheck 39920 80 = true := by
  decide +kernel

private theorem partitionGroup041_leaf08 : FlatLead.scan partitionIndexCheck 40000 80 = true := by
  decide +kernel

private theorem partitionGroup041_leaf09 : FlatLead.scan partitionIndexCheck 40080 80 = true := by
  decide +kernel

private theorem partitionGroup041_leaf10 : FlatLead.scan partitionIndexCheck 40160 80 = true := by
  decide +kernel

private theorem partitionGroup041_leaf11 : FlatLead.scan partitionIndexCheck 40240 80 = true := by
  decide +kernel

theorem partitionGroup041 : FlatLead.scan partitionIndexCheck 39360 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 39360) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 39360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 39360) (left := 80) (right := 160)
    partitionGroup041_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 39440) (left := 80) (right := 80)
    partitionGroup041_leaf01 partitionGroup041_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 39600) (left := 80) (right := 160)
    partitionGroup041_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 39680) (left := 80) (right := 80)
    partitionGroup041_leaf04 partitionGroup041_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 39840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 39840) (left := 80) (right := 160)
    partitionGroup041_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 39920) (left := 80) (right := 80)
    partitionGroup041_leaf07 partitionGroup041_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 40080) (left := 80) (right := 160)
    partitionGroup041_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 40160) (left := 80) (right := 80)
    partitionGroup041_leaf10 partitionGroup041_leaf11))))

end Elkies28.FinalProof
