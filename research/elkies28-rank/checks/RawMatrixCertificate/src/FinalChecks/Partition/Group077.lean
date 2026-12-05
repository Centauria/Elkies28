import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem partitionGroup077_leaf00 : FlatLead.scan partitionIndexCheck 73920 80 = true := by
  decide +kernel

private theorem partitionGroup077_leaf01 : FlatLead.scan partitionIndexCheck 74000 80 = true := by
  decide +kernel

private theorem partitionGroup077_leaf02 : FlatLead.scan partitionIndexCheck 74080 80 = true := by
  decide +kernel

private theorem partitionGroup077_leaf03 : FlatLead.scan partitionIndexCheck 74160 80 = true := by
  decide +kernel

private theorem partitionGroup077_leaf04 : FlatLead.scan partitionIndexCheck 74240 80 = true := by
  decide +kernel

private theorem partitionGroup077_leaf05 : FlatLead.scan partitionIndexCheck 74320 80 = true := by
  decide +kernel

private theorem partitionGroup077_leaf06 : FlatLead.scan partitionIndexCheck 74400 80 = true := by
  decide +kernel

private theorem partitionGroup077_leaf07 : FlatLead.scan partitionIndexCheck 74480 80 = true := by
  decide +kernel

private theorem partitionGroup077_leaf08 : FlatLead.scan partitionIndexCheck 74560 80 = true := by
  decide +kernel

private theorem partitionGroup077_leaf09 : FlatLead.scan partitionIndexCheck 74640 80 = true := by
  decide +kernel

private theorem partitionGroup077_leaf10 : FlatLead.scan partitionIndexCheck 74720 80 = true := by
  decide +kernel

private theorem partitionGroup077_leaf11 : FlatLead.scan partitionIndexCheck 74800 80 = true := by
  decide +kernel

theorem partitionGroup077 : FlatLead.scan partitionIndexCheck 73920 960 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 73920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 73920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 73920) (left := 80) (right := 160)
    partitionGroup077_leaf00 (FlatLead.scan_join (check := partitionIndexCheck) (start := 74000) (left := 80) (right := 80)
    partitionGroup077_leaf01 partitionGroup077_leaf02)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 74160) (left := 80) (right := 160)
    partitionGroup077_leaf03 (FlatLead.scan_join (check := partitionIndexCheck) (start := 74240) (left := 80) (right := 80)
    partitionGroup077_leaf04 partitionGroup077_leaf05))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 74400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 74400) (left := 80) (right := 160)
    partitionGroup077_leaf06 (FlatLead.scan_join (check := partitionIndexCheck) (start := 74480) (left := 80) (right := 80)
    partitionGroup077_leaf07 partitionGroup077_leaf08)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 74640) (left := 80) (right := 160)
    partitionGroup077_leaf09 (FlatLead.scan_join (check := partitionIndexCheck) (start := 74720) (left := 80) (right := 80)
    partitionGroup077_leaf10 partitionGroup077_leaf11))))

end Elkies28.FinalProof
