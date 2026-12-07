import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem residualGroup008_leaf00 : FlatLead.scan residualCheck 7680 80 = true := by
  decide +kernel

private theorem residualGroup008_leaf01 : FlatLead.scan residualCheck 7760 80 = true := by
  decide +kernel

private theorem residualGroup008_leaf02 : FlatLead.scan residualCheck 7840 80 = true := by
  decide +kernel

private theorem residualGroup008_leaf03 : FlatLead.scan residualCheck 7920 80 = true := by
  decide +kernel

private theorem residualGroup008_leaf04 : FlatLead.scan residualCheck 8000 80 = true := by
  decide +kernel

private theorem residualGroup008_leaf05 : FlatLead.scan residualCheck 8080 80 = true := by
  decide +kernel

private theorem residualGroup008_leaf06 : FlatLead.scan residualCheck 8160 80 = true := by
  decide +kernel

private theorem residualGroup008_leaf07 : FlatLead.scan residualCheck 8240 80 = true := by
  decide +kernel

private theorem residualGroup008_leaf08 : FlatLead.scan residualCheck 8320 80 = true := by
  decide +kernel

private theorem residualGroup008_leaf09 : FlatLead.scan residualCheck 8400 80 = true := by
  decide +kernel

private theorem residualGroup008_leaf10 : FlatLead.scan residualCheck 8480 80 = true := by
  decide +kernel

private theorem residualGroup008_leaf11 : FlatLead.scan residualCheck 8560 80 = true := by
  decide +kernel

theorem residualGroup008 : FlatLead.scan residualCheck 7680 960 = true :=
  (FlatLead.scan_join (check := residualCheck) (start := 7680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := residualCheck) (start := 7680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 7680) (left := 80) (right := 160)
    residualGroup008_leaf00 (FlatLead.scan_join (check := residualCheck) (start := 7760) (left := 80) (right := 80)
    residualGroup008_leaf01 residualGroup008_leaf02)) (FlatLead.scan_join (check := residualCheck) (start := 7920) (left := 80) (right := 160)
    residualGroup008_leaf03 (FlatLead.scan_join (check := residualCheck) (start := 8000) (left := 80) (right := 80)
    residualGroup008_leaf04 residualGroup008_leaf05))) (FlatLead.scan_join (check := residualCheck) (start := 8160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := residualCheck) (start := 8160) (left := 80) (right := 160)
    residualGroup008_leaf06 (FlatLead.scan_join (check := residualCheck) (start := 8240) (left := 80) (right := 80)
    residualGroup008_leaf07 residualGroup008_leaf08)) (FlatLead.scan_join (check := residualCheck) (start := 8400) (left := 80) (right := 160)
    residualGroup008_leaf09 (FlatLead.scan_join (check := residualCheck) (start := 8480) (left := 80) (right := 80)
    residualGroup008_leaf10 residualGroup008_leaf11))))

end Elkies28.FinalProof
