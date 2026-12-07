import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem residualGroup005_leaf00 : FlatLead.scan residualCheck 4800 80 = true := by
  decide +kernel

private theorem residualGroup005_leaf01 : FlatLead.scan residualCheck 4880 80 = true := by
  decide +kernel

private theorem residualGroup005_leaf02 : FlatLead.scan residualCheck 4960 80 = true := by
  decide +kernel

private theorem residualGroup005_leaf03 : FlatLead.scan residualCheck 5040 80 = true := by
  decide +kernel

private theorem residualGroup005_leaf04 : FlatLead.scan residualCheck 5120 80 = true := by
  decide +kernel

private theorem residualGroup005_leaf05 : FlatLead.scan residualCheck 5200 80 = true := by
  decide +kernel

private theorem residualGroup005_leaf06 : FlatLead.scan residualCheck 5280 80 = true := by
  decide +kernel

private theorem residualGroup005_leaf07 : FlatLead.scan residualCheck 5360 80 = true := by
  decide +kernel

private theorem residualGroup005_leaf08 : FlatLead.scan residualCheck 5440 80 = true := by
  decide +kernel

private theorem residualGroup005_leaf09 : FlatLead.scan residualCheck 5520 80 = true := by
  decide +kernel

private theorem residualGroup005_leaf10 : FlatLead.scan residualCheck 5600 80 = true := by
  decide +kernel

private theorem residualGroup005_leaf11 : FlatLead.scan residualCheck 5680 80 = true := by
  decide +kernel

theorem residualGroup005 : FlatLead.scan residualCheck 4800 960 = true :=
  (FlatLead.scan_join (check := residualCheck) (start := 4800) (left := 480) (right := 480)
    (FlatLead.scan_join (check := residualCheck) (start := 4800) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 4800) (left := 80) (right := 160)
    residualGroup005_leaf00 (FlatLead.scan_join (check := residualCheck) (start := 4880) (left := 80) (right := 80)
    residualGroup005_leaf01 residualGroup005_leaf02)) (FlatLead.scan_join (check := residualCheck) (start := 5040) (left := 80) (right := 160)
    residualGroup005_leaf03 (FlatLead.scan_join (check := residualCheck) (start := 5120) (left := 80) (right := 80)
    residualGroup005_leaf04 residualGroup005_leaf05))) (FlatLead.scan_join (check := residualCheck) (start := 5280) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 5280) (left := 80) (right := 160)
    residualGroup005_leaf06 (FlatLead.scan_join (check := residualCheck) (start := 5360) (left := 80) (right := 80)
    residualGroup005_leaf07 residualGroup005_leaf08)) (FlatLead.scan_join (check := residualCheck) (start := 5520) (left := 80) (right := 160)
    residualGroup005_leaf09 (FlatLead.scan_join (check := residualCheck) (start := 5600) (left := 80) (right := 80)
    residualGroup005_leaf10 residualGroup005_leaf11))))

end Elkies28.FinalProof
