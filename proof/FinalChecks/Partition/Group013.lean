import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup013_leaf00 : FlatLead.scan partitionIndexCheck 12480 80 = true := by
  decide +kernel

private theorem partitionGroup013_leaf01 : FlatLead.scan partitionIndexCheck 12560 80 = true := by
  decide +kernel

private theorem partitionGroup013_leaf02 : FlatLead.scan partitionIndexCheck 12640 80 = true := by
  decide +kernel

private theorem partitionGroup013_leaf03 : FlatLead.scan partitionIndexCheck 12720 80 = true := by
  decide +kernel

private theorem partitionGroup013_leaf04 : FlatLead.scan partitionIndexCheck 12800 80 = true := by
  decide +kernel

private theorem partitionGroup013_leaf05 : FlatLead.scan partitionIndexCheck 12880 80 = true := by
  decide +kernel

private theorem partitionGroup013_leaf06 : FlatLead.scan partitionIndexCheck 12960 80 = true := by
  decide +kernel

private theorem partitionGroup013_leaf07 : FlatLead.scan partitionIndexCheck 13040 80 = true := by
  decide +kernel

private theorem partitionGroup013_leaf08 : FlatLead.scan partitionIndexCheck 13120 80 = true := by
  decide +kernel

private theorem partitionGroup013_leaf09 : FlatLead.scan partitionIndexCheck 13200 80 = true := by
  decide +kernel

private theorem partitionGroup013_leaf10 : FlatLead.scan partitionIndexCheck 13280 80 = true := by
  decide +kernel

private theorem partitionGroup013_leaf11 : FlatLead.scan partitionIndexCheck 13360 80 = true := by
  decide +kernel

theorem partitionGroup013 : FlatLead.scan partitionIndexCheck 12480 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 12480) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 12480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 12480) (left := 80) (right := 160)
    partitionGroup013_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 12560) (left := 80) (right := 80)
    partitionGroup013_leaf01 partitionGroup013_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 12720) (left := 80) (right := 160)
    partitionGroup013_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 12800) (left := 80) (right := 80)
    partitionGroup013_leaf04 partitionGroup013_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 12960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 12960) (left := 80) (right := 160)
    partitionGroup013_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 13040) (left := 80) (right := 80)
    partitionGroup013_leaf07 partitionGroup013_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 13200) (left := 80) (right := 160)
    partitionGroup013_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 13280) (left := 80) (right := 80)
    partitionGroup013_leaf10 partitionGroup013_leaf11))))

end Elkies28.FinalProof
