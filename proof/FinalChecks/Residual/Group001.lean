import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem residualGroup001_leaf00 : FlatLead.scan residualCheck 960 80 = true := by
  decide +kernel

private theorem residualGroup001_leaf01 : FlatLead.scan residualCheck 1040 80 = true := by
  decide +kernel

private theorem residualGroup001_leaf02 : FlatLead.scan residualCheck 1120 80 = true := by
  decide +kernel

private theorem residualGroup001_leaf03 : FlatLead.scan residualCheck 1200 80 = true := by
  decide +kernel

private theorem residualGroup001_leaf04 : FlatLead.scan residualCheck 1280 80 = true := by
  decide +kernel

private theorem residualGroup001_leaf05 : FlatLead.scan residualCheck 1360 80 = true := by
  decide +kernel

private theorem residualGroup001_leaf06 : FlatLead.scan residualCheck 1440 80 = true := by
  decide +kernel

private theorem residualGroup001_leaf07 : FlatLead.scan residualCheck 1520 80 = true := by
  decide +kernel

private theorem residualGroup001_leaf08 : FlatLead.scan residualCheck 1600 80 = true := by
  decide +kernel

private theorem residualGroup001_leaf09 : FlatLead.scan residualCheck 1680 80 = true := by
  decide +kernel

private theorem residualGroup001_leaf10 : FlatLead.scan residualCheck 1760 80 = true := by
  decide +kernel

private theorem residualGroup001_leaf11 : FlatLead.scan residualCheck 1840 80 = true := by
  decide +kernel

theorem residualGroup001 : FlatLead.scan residualCheck 960 960 = true :=
  (FlatLead.scan_join (check := residualCheck) (start := 960) (left := 480) (right := 480)
    (FlatLead.scan_join (check := residualCheck) (start := 960) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 960) (left := 80) (right := 160)
    residualGroup001_leaf00 (FlatLead.scan_join (check := residualCheck) (start := 1040) (left := 80) (right := 80)
    residualGroup001_leaf01 residualGroup001_leaf02)) (FlatLead.scan_join (check := residualCheck) (start := 1200) (left := 80) (right := 160)
    residualGroup001_leaf03 (FlatLead.scan_join (check := residualCheck) (start := 1280) (left := 80) (right := 80)
    residualGroup001_leaf04 residualGroup001_leaf05))) (FlatLead.scan_join (check := residualCheck) (start := 1440) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 1440) (left := 80) (right := 160)
    residualGroup001_leaf06 (FlatLead.scan_join (check := residualCheck) (start := 1520) (left := 80) (right := 80)
    residualGroup001_leaf07 residualGroup001_leaf08)) (FlatLead.scan_join (check := residualCheck) (start := 1680) (left := 80) (right := 160)
    residualGroup001_leaf09 (FlatLead.scan_join (check := residualCheck) (start := 1760) (left := 80) (right := 80)
    residualGroup001_leaf10 residualGroup001_leaf11))))

end Elkies28.FinalProof
