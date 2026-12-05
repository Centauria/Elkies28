import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup074_leaf00 : FlatLead.scan partitionIndexCheck 71040 80 = true := by
  decide +kernel

private theorem partitionGroup074_leaf01 : FlatLead.scan partitionIndexCheck 71120 80 = true := by
  decide +kernel

private theorem partitionGroup074_leaf02 : FlatLead.scan partitionIndexCheck 71200 80 = true := by
  decide +kernel

private theorem partitionGroup074_leaf03 : FlatLead.scan partitionIndexCheck 71280 80 = true := by
  decide +kernel

private theorem partitionGroup074_leaf04 : FlatLead.scan partitionIndexCheck 71360 80 = true := by
  decide +kernel

private theorem partitionGroup074_leaf05 : FlatLead.scan partitionIndexCheck 71440 80 = true := by
  decide +kernel

private theorem partitionGroup074_leaf06 : FlatLead.scan partitionIndexCheck 71520 80 = true := by
  decide +kernel

private theorem partitionGroup074_leaf07 : FlatLead.scan partitionIndexCheck 71600 80 = true := by
  decide +kernel

private theorem partitionGroup074_leaf08 : FlatLead.scan partitionIndexCheck 71680 80 = true := by
  decide +kernel

private theorem partitionGroup074_leaf09 : FlatLead.scan partitionIndexCheck 71760 80 = true := by
  decide +kernel

private theorem partitionGroup074_leaf10 : FlatLead.scan partitionIndexCheck 71840 80 = true := by
  decide +kernel

private theorem partitionGroup074_leaf11 : FlatLead.scan partitionIndexCheck 71920 80 = true := by
  decide +kernel

theorem partitionGroup074 : FlatLead.scan partitionIndexCheck 71040 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 71040) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 71040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 71040) (left := 80) (right := 160)
    partitionGroup074_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 71120) (left := 80) (right := 80)
    partitionGroup074_leaf01 partitionGroup074_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 71280) (left := 80) (right := 160)
    partitionGroup074_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 71360) (left := 80) (right := 80)
    partitionGroup074_leaf04 partitionGroup074_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 71520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 71520) (left := 80) (right := 160)
    partitionGroup074_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 71600) (left := 80) (right := 80)
    partitionGroup074_leaf07 partitionGroup074_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 71760) (left := 80) (right := 160)
    partitionGroup074_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 71840) (left := 80) (right := 80)
    partitionGroup074_leaf10 partitionGroup074_leaf11))))

end Elkies28.FinalProof
