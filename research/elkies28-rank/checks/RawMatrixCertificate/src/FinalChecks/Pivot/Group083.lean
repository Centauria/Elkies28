import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup083_leaf00 : FlatLead.scan pivotCheck 79680 80 = true := by
  decide +kernel

private theorem pivotGroup083_leaf01 : FlatLead.scan pivotCheck 79760 80 = true := by
  decide +kernel

private theorem pivotGroup083_leaf02 : FlatLead.scan pivotCheck 79840 80 = true := by
  decide +kernel

private theorem pivotGroup083_leaf03 : FlatLead.scan pivotCheck 79920 80 = true := by
  decide +kernel

private theorem pivotGroup083_leaf04 : FlatLead.scan pivotCheck 80000 80 = true := by
  decide +kernel

private theorem pivotGroup083_leaf05 : FlatLead.scan pivotCheck 80080 80 = true := by
  decide +kernel

private theorem pivotGroup083_leaf06 : FlatLead.scan pivotCheck 80160 80 = true := by
  decide +kernel

private theorem pivotGroup083_leaf07 : FlatLead.scan pivotCheck 80240 80 = true := by
  decide +kernel

private theorem pivotGroup083_leaf08 : FlatLead.scan pivotCheck 80320 80 = true := by
  decide +kernel

private theorem pivotGroup083_leaf09 : FlatLead.scan pivotCheck 80400 80 = true := by
  decide +kernel

private theorem pivotGroup083_leaf10 : FlatLead.scan pivotCheck 80480 80 = true := by
  decide +kernel

private theorem pivotGroup083_leaf11 : FlatLead.scan pivotCheck 80560 80 = true := by
  decide +kernel

theorem pivotGroup083 : FlatLead.scan pivotCheck 79680 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 79680) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 79680) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 79680) (left := 80) (right := 160)
    pivotGroup083_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 79760) (left := 80) (right := 80)
    pivotGroup083_leaf01 pivotGroup083_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 79920) (left := 80) (right := 160)
    pivotGroup083_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 80000) (left := 80) (right := 80)
    pivotGroup083_leaf04 pivotGroup083_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 80160) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 80160) (left := 80) (right := 160)
    pivotGroup083_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 80240) (left := 80) (right := 80)
    pivotGroup083_leaf07 pivotGroup083_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 80400) (left := 80) (right := 160)
    pivotGroup083_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 80480) (left := 80) (right := 80)
    pivotGroup083_leaf10 pivotGroup083_leaf11))))

end Elkies28.FinalProof
