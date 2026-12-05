import FinalInput

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Elkies28.FinalProof

private theorem pivotGroup082_leaf00 : FlatLead.scan pivotCheck 78720 80 = true := by
  decide +kernel

private theorem pivotGroup082_leaf01 : FlatLead.scan pivotCheck 78800 80 = true := by
  decide +kernel

private theorem pivotGroup082_leaf02 : FlatLead.scan pivotCheck 78880 80 = true := by
  decide +kernel

private theorem pivotGroup082_leaf03 : FlatLead.scan pivotCheck 78960 80 = true := by
  decide +kernel

private theorem pivotGroup082_leaf04 : FlatLead.scan pivotCheck 79040 80 = true := by
  decide +kernel

private theorem pivotGroup082_leaf05 : FlatLead.scan pivotCheck 79120 80 = true := by
  decide +kernel

private theorem pivotGroup082_leaf06 : FlatLead.scan pivotCheck 79200 80 = true := by
  decide +kernel

private theorem pivotGroup082_leaf07 : FlatLead.scan pivotCheck 79280 80 = true := by
  decide +kernel

private theorem pivotGroup082_leaf08 : FlatLead.scan pivotCheck 79360 80 = true := by
  decide +kernel

private theorem pivotGroup082_leaf09 : FlatLead.scan pivotCheck 79440 80 = true := by
  decide +kernel

private theorem pivotGroup082_leaf10 : FlatLead.scan pivotCheck 79520 80 = true := by
  decide +kernel

private theorem pivotGroup082_leaf11 : FlatLead.scan pivotCheck 79600 80 = true := by
  decide +kernel

theorem pivotGroup082 : FlatLead.scan pivotCheck 78720 960 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 78720) (left := 480) (right := 480)
    (FlatLead.scan_join (check := pivotCheck) (start := 78720) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 78720) (left := 80) (right := 160)
    pivotGroup082_leaf00 (FlatLead.scan_join (check := pivotCheck) (start := 78800) (left := 80) (right := 80)
    pivotGroup082_leaf01 pivotGroup082_leaf02)) (FlatLead.scan_join (check := pivotCheck) (start := 78960) (left := 80) (right := 160)
    pivotGroup082_leaf03 (FlatLead.scan_join (check := pivotCheck) (start := 79040) (left := 80) (right := 80)
    pivotGroup082_leaf04 pivotGroup082_leaf05))) (FlatLead.scan_join (check := pivotCheck) (start := 79200) (left := 240) (right := 240)
    (FlatLead.scan_join (check := pivotCheck) (start := 79200) (left := 80) (right := 160)
    pivotGroup082_leaf06 (FlatLead.scan_join (check := pivotCheck) (start := 79280) (left := 80) (right := 80)
    pivotGroup082_leaf07 pivotGroup082_leaf08)) (FlatLead.scan_join (check := pivotCheck) (start := 79440) (left := 80) (right := 160)
    pivotGroup082_leaf09 (FlatLead.scan_join (check := pivotCheck) (start := 79520) (left := 80) (right := 80)
    pivotGroup082_leaf10 pivotGroup082_leaf11))))

end Elkies28.FinalProof
