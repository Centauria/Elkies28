import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup094_leaf00 : FlatLead.scan partitionIndexCheck 90240 80 = true := by
  decide +kernel

private theorem partitionGroup094_leaf01 : FlatLead.scan partitionIndexCheck 90320 80 = true := by
  decide +kernel

private theorem partitionGroup094_leaf02 : FlatLead.scan partitionIndexCheck 90400 80 = true := by
  decide +kernel

private theorem partitionGroup094_leaf03 : FlatLead.scan partitionIndexCheck 90480 80 = true := by
  decide +kernel

private theorem partitionGroup094_leaf04 : FlatLead.scan partitionIndexCheck 90560 80 = true := by
  decide +kernel

private theorem partitionGroup094_leaf05 : FlatLead.scan partitionIndexCheck 90640 80 = true := by
  decide +kernel

private theorem partitionGroup094_leaf06 : FlatLead.scan partitionIndexCheck 90720 80 = true := by
  decide +kernel

private theorem partitionGroup094_leaf07 : FlatLead.scan partitionIndexCheck 90800 80 = true := by
  decide +kernel

private theorem partitionGroup094_leaf08 : FlatLead.scan partitionIndexCheck 90880 80 = true := by
  decide +kernel

private theorem partitionGroup094_leaf09 : FlatLead.scan partitionIndexCheck 90960 80 = true := by
  decide +kernel

private theorem partitionGroup094_leaf10 : FlatLead.scan partitionIndexCheck 91040 80 = true := by
  decide +kernel

private theorem partitionGroup094_leaf11 : FlatLead.scan partitionIndexCheck 91120 80 = true := by
  decide +kernel

theorem partitionGroup094 : FlatLead.scan partitionIndexCheck 90240 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 90240) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 90240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 90240) (left := 80) (right := 160)
    partitionGroup094_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 90320) (left := 80) (right := 80)
    partitionGroup094_leaf01 partitionGroup094_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 90480) (left := 80) (right := 160)
    partitionGroup094_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 90560) (left := 80) (right := 80)
    partitionGroup094_leaf04 partitionGroup094_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 90720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 90720) (left := 80) (right := 160)
    partitionGroup094_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 90800) (left := 80) (right := 80)
    partitionGroup094_leaf07 partitionGroup094_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 90960) (left := 80) (right := 160)
    partitionGroup094_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 91040) (left := 80) (right := 80)
    partitionGroup094_leaf10 partitionGroup094_leaf11))))

end Elkies28.FinalProof
