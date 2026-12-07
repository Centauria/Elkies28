import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup049_leaf00 : FlatLead.scan partitionIndexCheck 47040 80 = true := by
  decide +kernel

private theorem partitionGroup049_leaf01 : FlatLead.scan partitionIndexCheck 47120 80 = true := by
  decide +kernel

private theorem partitionGroup049_leaf02 : FlatLead.scan partitionIndexCheck 47200 80 = true := by
  decide +kernel

private theorem partitionGroup049_leaf03 : FlatLead.scan partitionIndexCheck 47280 80 = true := by
  decide +kernel

private theorem partitionGroup049_leaf04 : FlatLead.scan partitionIndexCheck 47360 80 = true := by
  decide +kernel

private theorem partitionGroup049_leaf05 : FlatLead.scan partitionIndexCheck 47440 80 = true := by
  decide +kernel

private theorem partitionGroup049_leaf06 : FlatLead.scan partitionIndexCheck 47520 80 = true := by
  decide +kernel

private theorem partitionGroup049_leaf07 : FlatLead.scan partitionIndexCheck 47600 80 = true := by
  decide +kernel

private theorem partitionGroup049_leaf08 : FlatLead.scan partitionIndexCheck 47680 80 = true := by
  decide +kernel

private theorem partitionGroup049_leaf09 : FlatLead.scan partitionIndexCheck 47760 80 = true := by
  decide +kernel

private theorem partitionGroup049_leaf10 : FlatLead.scan partitionIndexCheck 47840 80 = true := by
  decide +kernel

private theorem partitionGroup049_leaf11 : FlatLead.scan partitionIndexCheck 47920 80 = true := by
  decide +kernel

theorem partitionGroup049 : FlatLead.scan partitionIndexCheck 47040 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 47040) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 47040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 47040) (left := 80) (right := 160)
    partitionGroup049_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 47120) (left := 80) (right := 80)
    partitionGroup049_leaf01 partitionGroup049_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 47280) (left := 80) (right := 160)
    partitionGroup049_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 47360) (left := 80) (right := 80)
    partitionGroup049_leaf04 partitionGroup049_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 47520) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 47520) (left := 80) (right := 160)
    partitionGroup049_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 47600) (left := 80) (right := 80)
    partitionGroup049_leaf07 partitionGroup049_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 47760) (left := 80) (right := 160)
    partitionGroup049_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 47840) (left := 80) (right := 80)
    partitionGroup049_leaf10 partitionGroup049_leaf11))))

end Elkies28.FinalProof
