import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup011_leaf00 : FlatLead.scan partitionIndexCheck 10560 80 = true := by
  decide +kernel

private theorem partitionGroup011_leaf01 : FlatLead.scan partitionIndexCheck 10640 80 = true := by
  decide +kernel

private theorem partitionGroup011_leaf02 : FlatLead.scan partitionIndexCheck 10720 80 = true := by
  decide +kernel

private theorem partitionGroup011_leaf03 : FlatLead.scan partitionIndexCheck 10800 80 = true := by
  decide +kernel

private theorem partitionGroup011_leaf04 : FlatLead.scan partitionIndexCheck 10880 80 = true := by
  decide +kernel

private theorem partitionGroup011_leaf05 : FlatLead.scan partitionIndexCheck 10960 80 = true := by
  decide +kernel

private theorem partitionGroup011_leaf06 : FlatLead.scan partitionIndexCheck 11040 80 = true := by
  decide +kernel

private theorem partitionGroup011_leaf07 : FlatLead.scan partitionIndexCheck 11120 80 = true := by
  decide +kernel

private theorem partitionGroup011_leaf08 : FlatLead.scan partitionIndexCheck 11200 80 = true := by
  decide +kernel

private theorem partitionGroup011_leaf09 : FlatLead.scan partitionIndexCheck 11280 80 = true := by
  decide +kernel

private theorem partitionGroup011_leaf10 : FlatLead.scan partitionIndexCheck 11360 80 = true := by
  decide +kernel

private theorem partitionGroup011_leaf11 : FlatLead.scan partitionIndexCheck 11440 80 = true := by
  decide +kernel

theorem partitionGroup011 : FlatLead.scan partitionIndexCheck 10560 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 10560) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 10560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 10560) (left := 80) (right := 160)
    partitionGroup011_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 10640) (left := 80) (right := 80)
    partitionGroup011_leaf01 partitionGroup011_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 10800) (left := 80) (right := 160)
    partitionGroup011_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 10880) (left := 80) (right := 80)
    partitionGroup011_leaf04 partitionGroup011_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 11040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 11040) (left := 80) (right := 160)
    partitionGroup011_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 11120) (left := 80) (right := 80)
    partitionGroup011_leaf07 partitionGroup011_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 11280) (left := 80) (right := 160)
    partitionGroup011_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 11360) (left := 80) (right := 80)
    partitionGroup011_leaf10 partitionGroup011_leaf11))))

end Elkies28.FinalProof
