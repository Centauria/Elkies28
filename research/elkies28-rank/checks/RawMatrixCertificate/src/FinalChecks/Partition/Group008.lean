import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup008_leaf00 : FlatLead.scan partitionIndexCheck 7680 80 = true := by
  decide +kernel

private theorem partitionGroup008_leaf01 : FlatLead.scan partitionIndexCheck 7760 80 = true := by
  decide +kernel

private theorem partitionGroup008_leaf02 : FlatLead.scan partitionIndexCheck 7840 80 = true := by
  decide +kernel

private theorem partitionGroup008_leaf03 : FlatLead.scan partitionIndexCheck 7920 80 = true := by
  decide +kernel

private theorem partitionGroup008_leaf04 : FlatLead.scan partitionIndexCheck 8000 80 = true := by
  decide +kernel

private theorem partitionGroup008_leaf05 : FlatLead.scan partitionIndexCheck 8080 80 = true := by
  decide +kernel

private theorem partitionGroup008_leaf06 : FlatLead.scan partitionIndexCheck 8160 80 = true := by
  decide +kernel

private theorem partitionGroup008_leaf07 : FlatLead.scan partitionIndexCheck 8240 80 = true := by
  decide +kernel

private theorem partitionGroup008_leaf08 : FlatLead.scan partitionIndexCheck 8320 80 = true := by
  decide +kernel

private theorem partitionGroup008_leaf09 : FlatLead.scan partitionIndexCheck 8400 80 = true := by
  decide +kernel

private theorem partitionGroup008_leaf10 : FlatLead.scan partitionIndexCheck 8480 80 = true := by
  decide +kernel

private theorem partitionGroup008_leaf11 : FlatLead.scan partitionIndexCheck 8560 80 = true := by
  decide +kernel

theorem partitionGroup008 : FlatLead.scan partitionIndexCheck 7680 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 7680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 7680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 7680) (left := 80) (right := 160)
    partitionGroup008_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 7760) (left := 80) (right := 80)
    partitionGroup008_leaf01 partitionGroup008_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 7920) (left := 80) (right := 160)
    partitionGroup008_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 8000) (left := 80) (right := 80)
    partitionGroup008_leaf04 partitionGroup008_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 8160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 8160) (left := 80) (right := 160)
    partitionGroup008_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 8240) (left := 80) (right := 80)
    partitionGroup008_leaf07 partitionGroup008_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 8400) (left := 80) (right := 160)
    partitionGroup008_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 8480) (left := 80) (right := 80)
    partitionGroup008_leaf10 partitionGroup008_leaf11))))

end Elkies28.FinalProof
