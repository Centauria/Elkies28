import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup061_leaf00 : FlatLead.scan partitionIndexCheck 58560 80 = true := by
  decide +kernel

private theorem partitionGroup061_leaf01 : FlatLead.scan partitionIndexCheck 58640 80 = true := by
  decide +kernel

private theorem partitionGroup061_leaf02 : FlatLead.scan partitionIndexCheck 58720 80 = true := by
  decide +kernel

private theorem partitionGroup061_leaf03 : FlatLead.scan partitionIndexCheck 58800 80 = true := by
  decide +kernel

private theorem partitionGroup061_leaf04 : FlatLead.scan partitionIndexCheck 58880 80 = true := by
  decide +kernel

private theorem partitionGroup061_leaf05 : FlatLead.scan partitionIndexCheck 58960 80 = true := by
  decide +kernel

private theorem partitionGroup061_leaf06 : FlatLead.scan partitionIndexCheck 59040 80 = true := by
  decide +kernel

private theorem partitionGroup061_leaf07 : FlatLead.scan partitionIndexCheck 59120 80 = true := by
  decide +kernel

private theorem partitionGroup061_leaf08 : FlatLead.scan partitionIndexCheck 59200 80 = true := by
  decide +kernel

private theorem partitionGroup061_leaf09 : FlatLead.scan partitionIndexCheck 59280 80 = true := by
  decide +kernel

private theorem partitionGroup061_leaf10 : FlatLead.scan partitionIndexCheck 59360 80 = true := by
  decide +kernel

private theorem partitionGroup061_leaf11 : FlatLead.scan partitionIndexCheck 59440 80 = true := by
  decide +kernel

theorem partitionGroup061 : FlatLead.scan partitionIndexCheck 58560 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 58560) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 58560) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 58560) (left := 80) (right := 160)
    partitionGroup061_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 58640) (left := 80) (right := 80)
    partitionGroup061_leaf01 partitionGroup061_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 58800) (left := 80) (right := 160)
    partitionGroup061_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 58880) (left := 80) (right := 80)
    partitionGroup061_leaf04 partitionGroup061_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 59040) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 59040) (left := 80) (right := 160)
    partitionGroup061_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 59120) (left := 80) (right := 80)
    partitionGroup061_leaf07 partitionGroup061_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 59280) (left := 80) (right := 160)
    partitionGroup061_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 59360) (left := 80) (right := 80)
    partitionGroup061_leaf10 partitionGroup061_leaf11))))

end Elkies28.FinalProof
