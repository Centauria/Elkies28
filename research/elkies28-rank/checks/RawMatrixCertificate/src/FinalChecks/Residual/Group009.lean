import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem residualGroup009_leaf00 : FlatLead.scan residualCheck 8640 80 = true := by
  decide +kernel

private theorem residualGroup009_leaf01 : FlatLead.scan residualCheck 8720 80 = true := by
  decide +kernel

private theorem residualGroup009_leaf02 : FlatLead.scan residualCheck 8800 80 = true := by
  decide +kernel

private theorem residualGroup009_leaf03 : FlatLead.scan residualCheck 8880 80 = true := by
  decide +kernel

private theorem residualGroup009_leaf04 : FlatLead.scan residualCheck 8960 80 = true := by
  decide +kernel

private theorem residualGroup009_leaf05 : FlatLead.scan residualCheck 9040 80 = true := by
  decide +kernel

private theorem residualGroup009_leaf06 : FlatLead.scan residualCheck 9120 80 = true := by
  decide +kernel

theorem residualGroup009 : FlatLead.scan residualCheck 8640 560 = true :=
  (FlatLead.scan_join (check := residualCheck) (start := 8640) (left := 240) (right := 320)
    (FlatLead.scan_join (check := residualCheck) (start := 8640) (left := 80) (right := 160)
    residualGroup009_leaf00 (FlatLead.scan_join (check := residualCheck) (start := 8720) (left := 80) (right := 80)
    residualGroup009_leaf01 residualGroup009_leaf02)) (FlatLead.scan_join (check := residualCheck) (start := 8880) (left := 160) (right := 160)
    (FlatLead.scan_join (check := residualCheck) (start := 8880) (left := 80) (right := 80)
    residualGroup009_leaf03 residualGroup009_leaf04) (FlatLead.scan_join (check := residualCheck) (start := 9040) (left := 80) (right := 80)
    residualGroup009_leaf05 residualGroup009_leaf06)))

end Elkies28.FinalProof
