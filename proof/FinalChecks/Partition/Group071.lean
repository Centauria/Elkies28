import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup071_leaf00 : FlatLead.scan partitionIndexCheck 68160 80 = true := by
  decide +kernel

private theorem partitionGroup071_leaf01 : FlatLead.scan partitionIndexCheck 68240 80 = true := by
  decide +kernel

private theorem partitionGroup071_leaf02 : FlatLead.scan partitionIndexCheck 68320 80 = true := by
  decide +kernel

private theorem partitionGroup071_leaf03 : FlatLead.scan partitionIndexCheck 68400 80 = true := by
  decide +kernel

private theorem partitionGroup071_leaf04 : FlatLead.scan partitionIndexCheck 68480 80 = true := by
  decide +kernel

private theorem partitionGroup071_leaf05 : FlatLead.scan partitionIndexCheck 68560 80 = true := by
  decide +kernel

private theorem partitionGroup071_leaf06 : FlatLead.scan partitionIndexCheck 68640 80 = true := by
  decide +kernel

private theorem partitionGroup071_leaf07 : FlatLead.scan partitionIndexCheck 68720 80 = true := by
  decide +kernel

private theorem partitionGroup071_leaf08 : FlatLead.scan partitionIndexCheck 68800 80 = true := by
  decide +kernel

private theorem partitionGroup071_leaf09 : FlatLead.scan partitionIndexCheck 68880 80 = true := by
  decide +kernel

private theorem partitionGroup071_leaf10 : FlatLead.scan partitionIndexCheck 68960 80 = true := by
  decide +kernel

private theorem partitionGroup071_leaf11 : FlatLead.scan partitionIndexCheck 69040 80 = true := by
  decide +kernel

theorem partitionGroup071 : FlatLead.scan partitionIndexCheck 68160 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 68160) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 68160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 68160) (left := 80) (right := 160)
    partitionGroup071_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 68240) (left := 80) (right := 80)
    partitionGroup071_leaf01 partitionGroup071_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 68400) (left := 80) (right := 160)
    partitionGroup071_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 68480) (left := 80) (right := 80)
    partitionGroup071_leaf04 partitionGroup071_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 68640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 68640) (left := 80) (right := 160)
    partitionGroup071_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 68720) (left := 80) (right := 80)
    partitionGroup071_leaf07 partitionGroup071_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 68880) (left := 80) (right := 160)
    partitionGroup071_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 68960) (left := 80) (right := 80)
    partitionGroup071_leaf10 partitionGroup071_leaf11))))

end Elkies28.FinalProof
