import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup054_leaf00 : FlatLead.scan partitionIndexCheck 51840 80 = true := by
  decide +kernel

private theorem partitionGroup054_leaf01 : FlatLead.scan partitionIndexCheck 51920 80 = true := by
  decide +kernel

private theorem partitionGroup054_leaf02 : FlatLead.scan partitionIndexCheck 52000 80 = true := by
  decide +kernel

private theorem partitionGroup054_leaf03 : FlatLead.scan partitionIndexCheck 52080 80 = true := by
  decide +kernel

private theorem partitionGroup054_leaf04 : FlatLead.scan partitionIndexCheck 52160 80 = true := by
  decide +kernel

private theorem partitionGroup054_leaf05 : FlatLead.scan partitionIndexCheck 52240 80 = true := by
  decide +kernel

private theorem partitionGroup054_leaf06 : FlatLead.scan partitionIndexCheck 52320 80 = true := by
  decide +kernel

private theorem partitionGroup054_leaf07 : FlatLead.scan partitionIndexCheck 52400 80 = true := by
  decide +kernel

private theorem partitionGroup054_leaf08 : FlatLead.scan partitionIndexCheck 52480 80 = true := by
  decide +kernel

private theorem partitionGroup054_leaf09 : FlatLead.scan partitionIndexCheck 52560 80 = true := by
  decide +kernel

private theorem partitionGroup054_leaf10 : FlatLead.scan partitionIndexCheck 52640 80 = true := by
  decide +kernel

private theorem partitionGroup054_leaf11 : FlatLead.scan partitionIndexCheck 52720 80 = true := by
  decide +kernel

theorem partitionGroup054 : FlatLead.scan partitionIndexCheck 51840 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 51840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 51840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 51840) (left := 80) (right := 160)
    partitionGroup054_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 51920) (left := 80) (right := 80)
    partitionGroup054_leaf01 partitionGroup054_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 52080) (left := 80) (right := 160)
    partitionGroup054_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 52160) (left := 80) (right := 80)
    partitionGroup054_leaf04 partitionGroup054_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 52320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 52320) (left := 80) (right := 160)
    partitionGroup054_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 52400) (left := 80) (right := 80)
    partitionGroup054_leaf07 partitionGroup054_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 52560) (left := 80) (right := 160)
    partitionGroup054_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 52640) (left := 80) (right := 80)
    partitionGroup054_leaf10 partitionGroup054_leaf11))))

end Elkies28.FinalProof
