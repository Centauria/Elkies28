import FullData.ExactInput

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace FullData.ExactChecks.Rows.G00155

open Elkies28.FlatLead

private theorem leaf_00 : scan FullData.ExactInput.rowCheck 148800 40 = true := by
  decide +kernel

private theorem leaf_01 : scan FullData.ExactInput.rowCheck 148840 40 = true := by
  decide +kernel

private theorem leaf_02 : scan FullData.ExactInput.rowCheck 148880 40 = true := by
  decide +kernel

private theorem leaf_03 : scan FullData.ExactInput.rowCheck 148920 40 = true := by
  decide +kernel

private theorem leaf_04 : scan FullData.ExactInput.rowCheck 148960 40 = true := by
  decide +kernel

private theorem leaf_05 : scan FullData.ExactInput.rowCheck 149000 40 = true := by
  decide +kernel

private theorem leaf_06 : scan FullData.ExactInput.rowCheck 149040 40 = true := by
  decide +kernel

private theorem leaf_07 : scan FullData.ExactInput.rowCheck 149080 40 = true := by
  decide +kernel

private theorem leaf_08 : scan FullData.ExactInput.rowCheck 149120 35 = true := by
  decide +kernel

private theorem join_0 : scan FullData.ExactInput.rowCheck 148800 80 = true :=
  scan_join (left := 40) (right := 40) leaf_00 leaf_01

private theorem join_1 : scan FullData.ExactInput.rowCheck 148880 80 = true :=
  scan_join (left := 40) (right := 40) leaf_02 leaf_03

private theorem join_2 : scan FullData.ExactInput.rowCheck 148960 80 = true :=
  scan_join (left := 40) (right := 40) leaf_04 leaf_05

private theorem join_3 : scan FullData.ExactInput.rowCheck 149040 80 = true :=
  scan_join (left := 40) (right := 40) leaf_06 leaf_07

private theorem join_4 : scan FullData.ExactInput.rowCheck 148800 160 = true :=
  scan_join (left := 80) (right := 80) join_0 join_1

private theorem join_5 : scan FullData.ExactInput.rowCheck 148960 160 = true :=
  scan_join (left := 80) (right := 80) join_2 join_3

private theorem join_6 : scan FullData.ExactInput.rowCheck 148800 320 = true :=
  scan_join (left := 160) (right := 160) join_4 join_5

private theorem join_7 : scan FullData.ExactInput.rowCheck 148800 355 = true :=
  scan_join (left := 320) (right := 35) join_6 leaf_08

theorem scanned : scan FullData.ExactInput.rowCheck 148800 355 = true := join_7

#print axioms scanned

end FullData.ExactChecks.Rows.G00155
