import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup059_leaf00 : FlatLead.scan partitionIndexCheck 56640 80 = true := by
  decide +kernel

private theorem partitionGroup059_leaf01 : FlatLead.scan partitionIndexCheck 56720 80 = true := by
  decide +kernel

private theorem partitionGroup059_leaf02 : FlatLead.scan partitionIndexCheck 56800 80 = true := by
  decide +kernel

private theorem partitionGroup059_leaf03 : FlatLead.scan partitionIndexCheck 56880 80 = true := by
  decide +kernel

private theorem partitionGroup059_leaf04 : FlatLead.scan partitionIndexCheck 56960 80 = true := by
  decide +kernel

private theorem partitionGroup059_leaf05 : FlatLead.scan partitionIndexCheck 57040 80 = true := by
  decide +kernel

private theorem partitionGroup059_leaf06 : FlatLead.scan partitionIndexCheck 57120 80 = true := by
  decide +kernel

private theorem partitionGroup059_leaf07 : FlatLead.scan partitionIndexCheck 57200 80 = true := by
  decide +kernel

private theorem partitionGroup059_leaf08 : FlatLead.scan partitionIndexCheck 57280 80 = true := by
  decide +kernel

private theorem partitionGroup059_leaf09 : FlatLead.scan partitionIndexCheck 57360 80 = true := by
  decide +kernel

private theorem partitionGroup059_leaf10 : FlatLead.scan partitionIndexCheck 57440 80 = true := by
  decide +kernel

private theorem partitionGroup059_leaf11 : FlatLead.scan partitionIndexCheck 57520 80 = true := by
  decide +kernel

theorem partitionGroup059 : FlatLead.scan partitionIndexCheck 56640 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 56640) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 56640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 56640) (left := 80) (right := 160)
    partitionGroup059_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 56720) (left := 80) (right := 80)
    partitionGroup059_leaf01 partitionGroup059_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 56880) (left := 80) (right := 160)
    partitionGroup059_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 56960) (left := 80) (right := 80)
    partitionGroup059_leaf04 partitionGroup059_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 57120) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 57120) (left := 80) (right := 160)
    partitionGroup059_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 57200) (left := 80) (right := 80)
    partitionGroup059_leaf07 partitionGroup059_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 57360) (left := 80) (right := 160)
    partitionGroup059_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 57440) (left := 80) (right := 80)
    partitionGroup059_leaf10 partitionGroup059_leaf11))))

end Elkies28.FinalProof
