import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem residualGroup007_leaf00 : FlatLead.scan residualCheck 6720 80 = true := by
  decide +kernel

private theorem residualGroup007_leaf01 : FlatLead.scan residualCheck 6800 80 = true := by
  decide +kernel

private theorem residualGroup007_leaf02 : FlatLead.scan residualCheck 6880 80 = true := by
  decide +kernel

private theorem residualGroup007_leaf03 : FlatLead.scan residualCheck 6960 80 = true := by
  decide +kernel

private theorem residualGroup007_leaf04 : FlatLead.scan residualCheck 7040 80 = true := by
  decide +kernel

private theorem residualGroup007_leaf05 : FlatLead.scan residualCheck 7120 80 = true := by
  decide +kernel

private theorem residualGroup007_leaf06 : FlatLead.scan residualCheck 7200 80 = true := by
  decide +kernel

private theorem residualGroup007_leaf07 : FlatLead.scan residualCheck 7280 80 = true := by
  decide +kernel

private theorem residualGroup007_leaf08 : FlatLead.scan residualCheck 7360 80 = true := by
  decide +kernel

private theorem residualGroup007_leaf09 : FlatLead.scan residualCheck 7440 80 = true := by
  decide +kernel

private theorem residualGroup007_leaf10 : FlatLead.scan residualCheck 7520 80 = true := by
  decide +kernel

private theorem residualGroup007_leaf11 : FlatLead.scan residualCheck 7600 80 = true := by
  decide +kernel

theorem residualGroup007 : FlatLead.scan residualCheck 6720 960 = true :=
  (FlatLead.scan_join (check := residualCheck) (start := 6720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := residualCheck) (start := 6720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 6720) (left := 80) (right := 160)
    residualGroup007_leaf00 (FlatLead.scan_join (check := residualCheck) (start := 6800) (left := 80) (right := 80)
    residualGroup007_leaf01 residualGroup007_leaf02)) (FlatLead.scan_join (check := residualCheck) (start := 6960) (left := 80) (right := 160)
    residualGroup007_leaf03 (FlatLead.scan_join (check := residualCheck) (start := 7040) (left := 80) (right := 80)
    residualGroup007_leaf04 residualGroup007_leaf05))) (FlatLead.scan_join (check := residualCheck) (start := 7200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 7200) (left := 80) (right := 160)
    residualGroup007_leaf06 (FlatLead.scan_join (check := residualCheck) (start := 7280) (left := 80) (right := 80)
    residualGroup007_leaf07 residualGroup007_leaf08)) (FlatLead.scan_join (check := residualCheck) (start := 7440) (left := 80) (right := 160)
    residualGroup007_leaf09 (FlatLead.scan_join (check := residualCheck) (start := 7520) (left := 80) (right := 80)
    residualGroup007_leaf10 residualGroup007_leaf11))))

end Elkies28.FinalProof
