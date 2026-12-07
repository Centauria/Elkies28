import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem residualGroup002_leaf00 : FlatLead.scan residualCheck 1920 80 = true := by
  decide +kernel

private theorem residualGroup002_leaf01 : FlatLead.scan residualCheck 2000 80 = true := by
  decide +kernel

private theorem residualGroup002_leaf02 : FlatLead.scan residualCheck 2080 80 = true := by
  decide +kernel

private theorem residualGroup002_leaf03 : FlatLead.scan residualCheck 2160 80 = true := by
  decide +kernel

private theorem residualGroup002_leaf04 : FlatLead.scan residualCheck 2240 80 = true := by
  decide +kernel

private theorem residualGroup002_leaf05 : FlatLead.scan residualCheck 2320 80 = true := by
  decide +kernel

private theorem residualGroup002_leaf06 : FlatLead.scan residualCheck 2400 80 = true := by
  decide +kernel

private theorem residualGroup002_leaf07 : FlatLead.scan residualCheck 2480 80 = true := by
  decide +kernel

private theorem residualGroup002_leaf08 : FlatLead.scan residualCheck 2560 80 = true := by
  decide +kernel

private theorem residualGroup002_leaf09 : FlatLead.scan residualCheck 2640 80 = true := by
  decide +kernel

private theorem residualGroup002_leaf10 : FlatLead.scan residualCheck 2720 80 = true := by
  decide +kernel

private theorem residualGroup002_leaf11 : FlatLead.scan residualCheck 2800 80 = true := by
  decide +kernel

theorem residualGroup002 : FlatLead.scan residualCheck 1920 960 = true :=
  (FlatLead.scan_join (check := residualCheck) (start := 1920) (left := 480) (right := 480)
    (FlatLead.scan_join (check := residualCheck) (start := 1920) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 1920) (left := 80) (right := 160)
    residualGroup002_leaf00 (FlatLead.scan_join (check := residualCheck) (start := 2000) (left := 80) (right := 80)
    residualGroup002_leaf01 residualGroup002_leaf02)) (FlatLead.scan_join (check := residualCheck) (start := 2160) (left := 80) (right := 160)
    residualGroup002_leaf03 (FlatLead.scan_join (check := residualCheck) (start := 2240) (left := 80) (right := 80)
    residualGroup002_leaf04 residualGroup002_leaf05))) (FlatLead.scan_join (check := residualCheck) (start := 2400) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 2400) (left := 80) (right := 160)
    residualGroup002_leaf06 (FlatLead.scan_join (check := residualCheck) (start := 2480) (left := 80) (right := 80)
    residualGroup002_leaf07 residualGroup002_leaf08)) (FlatLead.scan_join (check := residualCheck) (start := 2640) (left := 80) (right := 160)
    residualGroup002_leaf09 (FlatLead.scan_join (check := residualCheck) (start := 2720) (left := 80) (right := 80)
    residualGroup002_leaf10 residualGroup002_leaf11))))

end Elkies28.FinalProof
