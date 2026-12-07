import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup082_leaf00 : FlatLead.scan partitionIndexCheck 78720 80 = true := by
  decide +kernel

private theorem partitionGroup082_leaf01 : FlatLead.scan partitionIndexCheck 78800 80 = true := by
  decide +kernel

private theorem partitionGroup082_leaf02 : FlatLead.scan partitionIndexCheck 78880 80 = true := by
  decide +kernel

private theorem partitionGroup082_leaf03 : FlatLead.scan partitionIndexCheck 78960 80 = true := by
  decide +kernel

private theorem partitionGroup082_leaf04 : FlatLead.scan partitionIndexCheck 79040 80 = true := by
  decide +kernel

private theorem partitionGroup082_leaf05 : FlatLead.scan partitionIndexCheck 79120 80 = true := by
  decide +kernel

private theorem partitionGroup082_leaf06 : FlatLead.scan partitionIndexCheck 79200 80 = true := by
  decide +kernel

private theorem partitionGroup082_leaf07 : FlatLead.scan partitionIndexCheck 79280 80 = true := by
  decide +kernel

private theorem partitionGroup082_leaf08 : FlatLead.scan partitionIndexCheck 79360 80 = true := by
  decide +kernel

private theorem partitionGroup082_leaf09 : FlatLead.scan partitionIndexCheck 79440 80 = true := by
  decide +kernel

private theorem partitionGroup082_leaf10 : FlatLead.scan partitionIndexCheck 79520 80 = true := by
  decide +kernel

private theorem partitionGroup082_leaf11 : FlatLead.scan partitionIndexCheck 79600 80 = true := by
  decide +kernel

theorem partitionGroup082 : FlatLead.scan partitionIndexCheck 78720 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 78720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 78720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 78720) (left := 80) (right := 160)
    partitionGroup082_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 78800) (left := 80) (right := 80)
    partitionGroup082_leaf01 partitionGroup082_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 78960) (left := 80) (right := 160)
    partitionGroup082_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 79040) (left := 80) (right := 80)
    partitionGroup082_leaf04 partitionGroup082_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 79200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 79200) (left := 80) (right := 160)
    partitionGroup082_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 79280) (left := 80) (right := 80)
    partitionGroup082_leaf07 partitionGroup082_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 79440) (left := 80) (right := 160)
    partitionGroup082_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 79520) (left := 80) (right := 80)
    partitionGroup082_leaf10 partitionGroup082_leaf11))))

end Elkies28.FinalProof
