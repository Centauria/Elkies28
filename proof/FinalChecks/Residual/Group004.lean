import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem residualGroup004_leaf00 : FlatLead.scan residualCheck 3840 80 = true := by
  decide +kernel

private theorem residualGroup004_leaf01 : FlatLead.scan residualCheck 3920 80 = true := by
  decide +kernel

private theorem residualGroup004_leaf02 : FlatLead.scan residualCheck 4000 80 = true := by
  decide +kernel

private theorem residualGroup004_leaf03 : FlatLead.scan residualCheck 4080 80 = true := by
  decide +kernel

private theorem residualGroup004_leaf04 : FlatLead.scan residualCheck 4160 80 = true := by
  decide +kernel

private theorem residualGroup004_leaf05 : FlatLead.scan residualCheck 4240 80 = true := by
  decide +kernel

private theorem residualGroup004_leaf06 : FlatLead.scan residualCheck 4320 80 = true := by
  decide +kernel

private theorem residualGroup004_leaf07 : FlatLead.scan residualCheck 4400 80 = true := by
  decide +kernel

private theorem residualGroup004_leaf08 : FlatLead.scan residualCheck 4480 80 = true := by
  decide +kernel

private theorem residualGroup004_leaf09 : FlatLead.scan residualCheck 4560 80 = true := by
  decide +kernel

private theorem residualGroup004_leaf10 : FlatLead.scan residualCheck 4640 80 = true := by
  decide +kernel

private theorem residualGroup004_leaf11 : FlatLead.scan residualCheck 4720 80 = true := by
  decide +kernel

theorem residualGroup004 : FlatLead.scan residualCheck 3840 960 = true :=
  (FlatLead.scan_join (check := residualCheck) (start := 3840) (left := 480) (right := 480)
    (FlatLead.scan_join (check := residualCheck) (start := 3840) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 3840) (left := 80) (right := 160)
    residualGroup004_leaf00 (FlatLead.scan_join (check := residualCheck) (start := 3920) (left := 80) (right := 80)
    residualGroup004_leaf01 residualGroup004_leaf02)) (FlatLead.scan_join (check := residualCheck) (start := 4080) (left := 80) (right := 160)
    residualGroup004_leaf03 (FlatLead.scan_join (check := residualCheck) (start := 4160) (left := 80) (right := 80)
    residualGroup004_leaf04 residualGroup004_leaf05))) (FlatLead.scan_join (check := residualCheck) (start := 4320) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 4320) (left := 80) (right := 160)
    residualGroup004_leaf06 (FlatLead.scan_join (check := residualCheck) (start := 4400) (left := 80) (right := 80)
    residualGroup004_leaf07 residualGroup004_leaf08)) (FlatLead.scan_join (check := residualCheck) (start := 4560) (left := 80) (right := 160)
    residualGroup004_leaf09 (FlatLead.scan_join (check := residualCheck) (start := 4640) (left := 80) (right := 80)
    residualGroup004_leaf10 residualGroup004_leaf11))))

end Elkies28.FinalProof
