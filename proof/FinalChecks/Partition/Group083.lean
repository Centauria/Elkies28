import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup083_leaf00 : FlatLead.scan partitionIndexCheck 79680 80 = true := by
  decide +kernel

private theorem partitionGroup083_leaf01 : FlatLead.scan partitionIndexCheck 79760 80 = true := by
  decide +kernel

private theorem partitionGroup083_leaf02 : FlatLead.scan partitionIndexCheck 79840 80 = true := by
  decide +kernel

private theorem partitionGroup083_leaf03 : FlatLead.scan partitionIndexCheck 79920 80 = true := by
  decide +kernel

private theorem partitionGroup083_leaf04 : FlatLead.scan partitionIndexCheck 80000 80 = true := by
  decide +kernel

private theorem partitionGroup083_leaf05 : FlatLead.scan partitionIndexCheck 80080 80 = true := by
  decide +kernel

private theorem partitionGroup083_leaf06 : FlatLead.scan partitionIndexCheck 80160 80 = true := by
  decide +kernel

private theorem partitionGroup083_leaf07 : FlatLead.scan partitionIndexCheck 80240 80 = true := by
  decide +kernel

private theorem partitionGroup083_leaf08 : FlatLead.scan partitionIndexCheck 80320 80 = true := by
  decide +kernel

private theorem partitionGroup083_leaf09 : FlatLead.scan partitionIndexCheck 80400 80 = true := by
  decide +kernel

private theorem partitionGroup083_leaf10 : FlatLead.scan partitionIndexCheck 80480 80 = true := by
  decide +kernel

private theorem partitionGroup083_leaf11 : FlatLead.scan partitionIndexCheck 80560 80 = true := by
  decide +kernel

theorem partitionGroup083 : FlatLead.scan partitionIndexCheck 79680 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 79680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 79680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 79680) (left := 80) (right := 160)
    partitionGroup083_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 79760) (left := 80) (right := 80)
    partitionGroup083_leaf01 partitionGroup083_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 79920) (left := 80) (right := 160)
    partitionGroup083_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 80000) (left := 80) (right := 80)
    partitionGroup083_leaf04 partitionGroup083_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 80160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 80160) (left := 80) (right := 160)
    partitionGroup083_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 80240) (left := 80) (right := 80)
    partitionGroup083_leaf07 partitionGroup083_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 80400) (left := 80) (right := 160)
    partitionGroup083_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 80480) (left := 80) (right := 80)
    partitionGroup083_leaf10 partitionGroup083_leaf11))))

end Elkies28.FinalProof
