import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup057_leaf00 : FlatLead.scan partitionIndexCheck 54720 80 = true := by
  decide +kernel

private theorem partitionGroup057_leaf01 : FlatLead.scan partitionIndexCheck 54800 80 = true := by
  decide +kernel

private theorem partitionGroup057_leaf02 : FlatLead.scan partitionIndexCheck 54880 80 = true := by
  decide +kernel

private theorem partitionGroup057_leaf03 : FlatLead.scan partitionIndexCheck 54960 80 = true := by
  decide +kernel

private theorem partitionGroup057_leaf04 : FlatLead.scan partitionIndexCheck 55040 80 = true := by
  decide +kernel

private theorem partitionGroup057_leaf05 : FlatLead.scan partitionIndexCheck 55120 80 = true := by
  decide +kernel

private theorem partitionGroup057_leaf06 : FlatLead.scan partitionIndexCheck 55200 80 = true := by
  decide +kernel

private theorem partitionGroup057_leaf07 : FlatLead.scan partitionIndexCheck 55280 80 = true := by
  decide +kernel

private theorem partitionGroup057_leaf08 : FlatLead.scan partitionIndexCheck 55360 80 = true := by
  decide +kernel

private theorem partitionGroup057_leaf09 : FlatLead.scan partitionIndexCheck 55440 80 = true := by
  decide +kernel

private theorem partitionGroup057_leaf10 : FlatLead.scan partitionIndexCheck 55520 80 = true := by
  decide +kernel

private theorem partitionGroup057_leaf11 : FlatLead.scan partitionIndexCheck 55600 80 = true := by
  decide +kernel

theorem partitionGroup057 : FlatLead.scan partitionIndexCheck 54720 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 54720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 54720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 54720) (left := 80) (right := 160)
    partitionGroup057_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 54800) (left := 80) (right := 80)
    partitionGroup057_leaf01 partitionGroup057_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 54960) (left := 80) (right := 160)
    partitionGroup057_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 55040) (left := 80) (right := 80)
    partitionGroup057_leaf04 partitionGroup057_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 55200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 55200) (left := 80) (right := 160)
    partitionGroup057_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 55280) (left := 80) (right := 80)
    partitionGroup057_leaf07 partitionGroup057_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 55440) (left := 80) (right := 160)
    partitionGroup057_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 55520) (left := 80) (right := 80)
    partitionGroup057_leaf10 partitionGroup057_leaf11))))

end Elkies28.FinalProof
