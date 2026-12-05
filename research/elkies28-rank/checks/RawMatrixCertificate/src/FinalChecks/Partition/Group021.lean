import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup021_leaf00 : FlatLead.scan partitionIndexCheck 20160 80 = true := by
  decide +kernel

private theorem partitionGroup021_leaf01 : FlatLead.scan partitionIndexCheck 20240 80 = true := by
  decide +kernel

private theorem partitionGroup021_leaf02 : FlatLead.scan partitionIndexCheck 20320 80 = true := by
  decide +kernel

private theorem partitionGroup021_leaf03 : FlatLead.scan partitionIndexCheck 20400 80 = true := by
  decide +kernel

private theorem partitionGroup021_leaf04 : FlatLead.scan partitionIndexCheck 20480 80 = true := by
  decide +kernel

private theorem partitionGroup021_leaf05 : FlatLead.scan partitionIndexCheck 20560 80 = true := by
  decide +kernel

private theorem partitionGroup021_leaf06 : FlatLead.scan partitionIndexCheck 20640 80 = true := by
  decide +kernel

private theorem partitionGroup021_leaf07 : FlatLead.scan partitionIndexCheck 20720 80 = true := by
  decide +kernel

private theorem partitionGroup021_leaf08 : FlatLead.scan partitionIndexCheck 20800 80 = true := by
  decide +kernel

private theorem partitionGroup021_leaf09 : FlatLead.scan partitionIndexCheck 20880 80 = true := by
  decide +kernel

private theorem partitionGroup021_leaf10 : FlatLead.scan partitionIndexCheck 20960 80 = true := by
  decide +kernel

private theorem partitionGroup021_leaf11 : FlatLead.scan partitionIndexCheck 21040 80 = true := by
  decide +kernel

theorem partitionGroup021 : FlatLead.scan partitionIndexCheck 20160 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 20160) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 20160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 20160) (left := 80) (right := 160)
    partitionGroup021_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 20240) (left := 80) (right := 80)
    partitionGroup021_leaf01 partitionGroup021_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 20400) (left := 80) (right := 160)
    partitionGroup021_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 20480) (left := 80) (right := 80)
    partitionGroup021_leaf04 partitionGroup021_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 20640) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 20640) (left := 80) (right := 160)
    partitionGroup021_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 20720) (left := 80) (right := 80)
    partitionGroup021_leaf07 partitionGroup021_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 20880) (left := 80) (right := 160)
    partitionGroup021_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 20960) (left := 80) (right := 80)
    partitionGroup021_leaf10 partitionGroup021_leaf11))))

end Elkies28.FinalProof
