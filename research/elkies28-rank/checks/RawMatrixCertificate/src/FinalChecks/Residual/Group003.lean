import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem residualGroup003_leaf00 : FlatLead.scan residualCheck 2880 80 = true := by
  decide +kernel

private theorem residualGroup003_leaf01 : FlatLead.scan residualCheck 2960 80 = true := by
  decide +kernel

private theorem residualGroup003_leaf02 : FlatLead.scan residualCheck 3040 80 = true := by
  decide +kernel

private theorem residualGroup003_leaf03 : FlatLead.scan residualCheck 3120 80 = true := by
  decide +kernel

private theorem residualGroup003_leaf04 : FlatLead.scan residualCheck 3200 80 = true := by
  decide +kernel

private theorem residualGroup003_leaf05 : FlatLead.scan residualCheck 3280 80 = true := by
  decide +kernel

private theorem residualGroup003_leaf06 : FlatLead.scan residualCheck 3360 80 = true := by
  decide +kernel

private theorem residualGroup003_leaf07 : FlatLead.scan residualCheck 3440 80 = true := by
  decide +kernel

private theorem residualGroup003_leaf08 : FlatLead.scan residualCheck 3520 80 = true := by
  decide +kernel

private theorem residualGroup003_leaf09 : FlatLead.scan residualCheck 3600 80 = true := by
  decide +kernel

private theorem residualGroup003_leaf10 : FlatLead.scan residualCheck 3680 80 = true := by
  decide +kernel

private theorem residualGroup003_leaf11 : FlatLead.scan residualCheck 3760 80 = true := by
  decide +kernel

theorem residualGroup003 : FlatLead.scan residualCheck 2880 960 = true :=
  (FlatLead.scan_join (check := residualCheck) (start := 2880) (left := 480) (right := 480)
    (FlatLead.scan_join (check := residualCheck) (start := 2880) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 2880) (left := 80) (right := 160)
    residualGroup003_leaf00 (FlatLead.scan_join (check := residualCheck) (start := 2960) (left := 80) (right := 80)
    residualGroup003_leaf01 residualGroup003_leaf02)) (FlatLead.scan_join (check := residualCheck) (start := 3120) (left := 80) (right := 160)
    residualGroup003_leaf03 (FlatLead.scan_join (check := residualCheck) (start := 3200) (left := 80) (right := 80)
    residualGroup003_leaf04 residualGroup003_leaf05))) (FlatLead.scan_join (check := residualCheck) (start := 3360) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 3360) (left := 80) (right := 160)
    residualGroup003_leaf06 (FlatLead.scan_join (check := residualCheck) (start := 3440) (left := 80) (right := 80)
    residualGroup003_leaf07 residualGroup003_leaf08)) (FlatLead.scan_join (check := residualCheck) (start := 3600) (left := 80) (right := 160)
    residualGroup003_leaf09 (FlatLead.scan_join (check := residualCheck) (start := 3680) (left := 80) (right := 80)
    residualGroup003_leaf10 residualGroup003_leaf11))))

end Elkies28.FinalProof
