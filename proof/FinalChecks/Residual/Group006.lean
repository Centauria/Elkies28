import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem residualGroup006_leaf00 : FlatLead.scan residualCheck 5760 80 = true := by
  decide +kernel

private theorem residualGroup006_leaf01 : FlatLead.scan residualCheck 5840 80 = true := by
  decide +kernel

private theorem residualGroup006_leaf02 : FlatLead.scan residualCheck 5920 80 = true := by
  decide +kernel

private theorem residualGroup006_leaf03 : FlatLead.scan residualCheck 6000 80 = true := by
  decide +kernel

private theorem residualGroup006_leaf04 : FlatLead.scan residualCheck 6080 80 = true := by
  decide +kernel

private theorem residualGroup006_leaf05 : FlatLead.scan residualCheck 6160 80 = true := by
  decide +kernel

private theorem residualGroup006_leaf06 : FlatLead.scan residualCheck 6240 80 = true := by
  decide +kernel

private theorem residualGroup006_leaf07 : FlatLead.scan residualCheck 6320 80 = true := by
  decide +kernel

private theorem residualGroup006_leaf08 : FlatLead.scan residualCheck 6400 80 = true := by
  decide +kernel

private theorem residualGroup006_leaf09 : FlatLead.scan residualCheck 6480 80 = true := by
  decide +kernel

private theorem residualGroup006_leaf10 : FlatLead.scan residualCheck 6560 80 = true := by
  decide +kernel

private theorem residualGroup006_leaf11 : FlatLead.scan residualCheck 6640 80 = true := by
  decide +kernel

theorem residualGroup006 : FlatLead.scan residualCheck 5760 960 = true :=
  (FlatLead.scan_join (check := residualCheck) (start := 5760) (left := 480) (right := 480)
    (FlatLead.scan_join (check := residualCheck) (start := 5760) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 5760) (left := 80) (right := 160)
    residualGroup006_leaf00 (FlatLead.scan_join (check := residualCheck) (start := 5840) (left := 80) (right := 80)
    residualGroup006_leaf01 residualGroup006_leaf02)) (FlatLead.scan_join (check := residualCheck) (start := 6000) (left := 80) (right := 160)
    residualGroup006_leaf03 (FlatLead.scan_join (check := residualCheck) (start := 6080) (left := 80) (right := 80)
    residualGroup006_leaf04 residualGroup006_leaf05))) (FlatLead.scan_join (check := residualCheck) (start := 6240) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 6240) (left := 80) (right := 160)
    residualGroup006_leaf06 (FlatLead.scan_join (check := residualCheck) (start := 6320) (left := 80) (right := 80)
    residualGroup006_leaf07 residualGroup006_leaf08)) (FlatLead.scan_join (check := residualCheck) (start := 6480) (left := 80) (right := 160)
    residualGroup006_leaf09 (FlatLead.scan_join (check := residualCheck) (start := 6560) (left := 80) (right := 80)
    residualGroup006_leaf10 residualGroup006_leaf11))))

end Elkies28.FinalProof
