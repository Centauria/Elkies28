import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem residualGroup000_leaf00 : FlatLead.scan residualCheck 0 80 = true := by
  decide +kernel

private theorem residualGroup000_leaf01 : FlatLead.scan residualCheck 80 80 = true := by
  decide +kernel

private theorem residualGroup000_leaf02 : FlatLead.scan residualCheck 160 80 = true := by
  decide +kernel

private theorem residualGroup000_leaf03 : FlatLead.scan residualCheck 240 80 = true := by
  decide +kernel

private theorem residualGroup000_leaf04 : FlatLead.scan residualCheck 320 80 = true := by
  decide +kernel

private theorem residualGroup000_leaf05 : FlatLead.scan residualCheck 400 80 = true := by
  decide +kernel

private theorem residualGroup000_leaf06 : FlatLead.scan residualCheck 480 80 = true := by
  decide +kernel

private theorem residualGroup000_leaf07 : FlatLead.scan residualCheck 560 80 = true := by
  decide +kernel

private theorem residualGroup000_leaf08 : FlatLead.scan residualCheck 640 80 = true := by
  decide +kernel

private theorem residualGroup000_leaf09 : FlatLead.scan residualCheck 720 80 = true := by
  decide +kernel

private theorem residualGroup000_leaf10 : FlatLead.scan residualCheck 800 80 = true := by
  decide +kernel

private theorem residualGroup000_leaf11 : FlatLead.scan residualCheck 880 80 = true := by
  decide +kernel

theorem residualGroup000 : FlatLead.scan residualCheck 0 960 = true :=
  (FlatLead.scan_join (check := residualCheck) (start := 0) (left := 480) (right := 480)
    (FlatLead.scan_join (check := residualCheck) (start := 0) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 0) (left := 80) (right := 160)
    residualGroup000_leaf00 (FlatLead.scan_join (check := residualCheck) (start := 80) (left := 80) (right := 80)
    residualGroup000_leaf01 residualGroup000_leaf02)) (FlatLead.scan_join (check := residualCheck) (start := 240) (left := 80) (right := 160)
    residualGroup000_leaf03 (FlatLead.scan_join (check := residualCheck) (start := 320) (left := 80) (right := 80)
    residualGroup000_leaf04 residualGroup000_leaf05))) (FlatLead.scan_join (check := residualCheck) (start := 480) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 480) (left := 80) (right := 160)
    residualGroup000_leaf06 (FlatLead.scan_join (check := residualCheck) (start := 560) (left := 80) (right := 80)
    residualGroup000_leaf07 residualGroup000_leaf08)) (FlatLead.scan_join (check := residualCheck) (start := 720) (left := 80) (right := 160)
    residualGroup000_leaf09 (FlatLead.scan_join (check := residualCheck) (start := 800) (left := 80) (right := 80)
    residualGroup000_leaf10 residualGroup000_leaf11))))

end Elkies28.FinalProof
