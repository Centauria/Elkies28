import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup095_leaf00 : FlatLead.scan partitionIndexCheck 91200 80 = true := by
  decide +kernel

private theorem partitionGroup095_leaf01 : FlatLead.scan partitionIndexCheck 91280 80 = true := by
  decide +kernel

private theorem partitionGroup095_leaf02 : FlatLead.scan partitionIndexCheck 91360 80 = true := by
  decide +kernel

private theorem partitionGroup095_leaf03 : FlatLead.scan partitionIndexCheck 91440 80 = true := by
  decide +kernel

private theorem partitionGroup095_leaf04 : FlatLead.scan partitionIndexCheck 91520 80 = true := by
  decide +kernel

private theorem partitionGroup095_leaf05 : FlatLead.scan partitionIndexCheck 91600 80 = true := by
  decide +kernel

private theorem partitionGroup095_leaf06 : FlatLead.scan partitionIndexCheck 91680 80 = true := by
  decide +kernel

private theorem partitionGroup095_leaf07 : FlatLead.scan partitionIndexCheck 91760 80 = true := by
  decide +kernel

private theorem partitionGroup095_leaf08 : FlatLead.scan partitionIndexCheck 91840 80 = true := by
  decide +kernel

private theorem partitionGroup095_leaf09 : FlatLead.scan partitionIndexCheck 91920 80 = true := by
  decide +kernel

private theorem partitionGroup095_leaf10 : FlatLead.scan partitionIndexCheck 92000 80 = true := by
  decide +kernel

private theorem partitionGroup095_leaf11 : FlatLead.scan partitionIndexCheck 92080 80 = true := by
  decide +kernel

theorem partitionGroup095 : FlatLead.scan partitionIndexCheck 91200 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 91200) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 91200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 91200) (left := 80) (right := 160)
    partitionGroup095_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 91280) (left := 80) (right := 80)
    partitionGroup095_leaf01 partitionGroup095_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 91440) (left := 80) (right := 160)
    partitionGroup095_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 91520) (left := 80) (right := 80)
    partitionGroup095_leaf04 partitionGroup095_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 91680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 91680) (left := 80) (right := 160)
    partitionGroup095_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 91760) (left := 80) (right := 80)
    partitionGroup095_leaf07 partitionGroup095_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 91920) (left := 80) (right := 160)
    partitionGroup095_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 92000) (left := 80) (right := 80)
    partitionGroup095_leaf10 partitionGroup095_leaf11))))

end Elkies28.FinalProof
