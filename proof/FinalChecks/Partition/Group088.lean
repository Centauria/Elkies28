import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup088_leaf00 : FlatLead.scan partitionIndexCheck 84480 80 = true := by
  decide +kernel

private theorem partitionGroup088_leaf01 : FlatLead.scan partitionIndexCheck 84560 80 = true := by
  decide +kernel

private theorem partitionGroup088_leaf02 : FlatLead.scan partitionIndexCheck 84640 80 = true := by
  decide +kernel

private theorem partitionGroup088_leaf03 : FlatLead.scan partitionIndexCheck 84720 80 = true := by
  decide +kernel

private theorem partitionGroup088_leaf04 : FlatLead.scan partitionIndexCheck 84800 80 = true := by
  decide +kernel

private theorem partitionGroup088_leaf05 : FlatLead.scan partitionIndexCheck 84880 80 = true := by
  decide +kernel

private theorem partitionGroup088_leaf06 : FlatLead.scan partitionIndexCheck 84960 80 = true := by
  decide +kernel

private theorem partitionGroup088_leaf07 : FlatLead.scan partitionIndexCheck 85040 80 = true := by
  decide +kernel

private theorem partitionGroup088_leaf08 : FlatLead.scan partitionIndexCheck 85120 80 = true := by
  decide +kernel

private theorem partitionGroup088_leaf09 : FlatLead.scan partitionIndexCheck 85200 80 = true := by
  decide +kernel

private theorem partitionGroup088_leaf10 : FlatLead.scan partitionIndexCheck 85280 80 = true := by
  decide +kernel

private theorem partitionGroup088_leaf11 : FlatLead.scan partitionIndexCheck 85360 80 = true := by
  decide +kernel

theorem partitionGroup088 : FlatLead.scan partitionIndexCheck 84480 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 84480) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 84480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 84480) (left := 80) (right := 160)
    partitionGroup088_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 84560) (left := 80) (right := 80)
    partitionGroup088_leaf01 partitionGroup088_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 84720) (left := 80) (right := 160)
    partitionGroup088_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 84800) (left := 80) (right := 80)
    partitionGroup088_leaf04 partitionGroup088_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 84960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 84960) (left := 80) (right := 160)
    partitionGroup088_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 85040) (left := 80) (right := 80)
    partitionGroup088_leaf07 partitionGroup088_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 85200) (left := 80) (right := 160)
    partitionGroup088_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 85280) (left := 80) (right := 80)
    partitionGroup088_leaf10 partitionGroup088_leaf11))))

end Elkies28.FinalProof
