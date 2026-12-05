import FullData.ExactInput

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace FullData.ExactChecks.Hits.G00096

open Elkies28.FlatLead

private theorem leaf_00 : scan FullData.ExactInput.hitCheck 92160 40 = true := by
  decide +kernel

private theorem leaf_01 : scan FullData.ExactInput.hitCheck 92200 40 = true := by
  decide +kernel

private theorem leaf_02 : scan FullData.ExactInput.hitCheck 92240 40 = true := by
  decide +kernel

private theorem leaf_03 : scan FullData.ExactInput.hitCheck 92280 40 = true := by
  decide +kernel

private theorem leaf_04 : scan FullData.ExactInput.hitCheck 92320 40 = true := by
  decide +kernel

private theorem leaf_05 : scan FullData.ExactInput.hitCheck 92360 40 = true := by
  decide +kernel

private theorem leaf_06 : scan FullData.ExactInput.hitCheck 92400 40 = true := by
  decide +kernel

private theorem leaf_07 : scan FullData.ExactInput.hitCheck 92440 40 = true := by
  decide +kernel

private theorem leaf_08 : scan FullData.ExactInput.hitCheck 92480 40 = true := by
  decide +kernel

private theorem leaf_09 : scan FullData.ExactInput.hitCheck 92520 40 = true := by
  decide +kernel

private theorem leaf_10 : scan FullData.ExactInput.hitCheck 92560 40 = true := by
  decide +kernel

private theorem leaf_11 : scan FullData.ExactInput.hitCheck 92600 38 = true := by
  decide +kernel

private theorem join_0 : scan FullData.ExactInput.hitCheck 92160 80 = true :=
  scan_join (left := 40) (right := 40) leaf_00 leaf_01

private theorem join_1 : scan FullData.ExactInput.hitCheck 92240 80 = true :=
  scan_join (left := 40) (right := 40) leaf_02 leaf_03

private theorem join_2 : scan FullData.ExactInput.hitCheck 92320 80 = true :=
  scan_join (left := 40) (right := 40) leaf_04 leaf_05

private theorem join_3 : scan FullData.ExactInput.hitCheck 92400 80 = true :=
  scan_join (left := 40) (right := 40) leaf_06 leaf_07

private theorem join_4 : scan FullData.ExactInput.hitCheck 92480 80 = true :=
  scan_join (left := 40) (right := 40) leaf_08 leaf_09

private theorem join_5 : scan FullData.ExactInput.hitCheck 92560 78 = true :=
  scan_join (left := 40) (right := 38) leaf_10 leaf_11

private theorem join_6 : scan FullData.ExactInput.hitCheck 92160 160 = true :=
  scan_join (left := 80) (right := 80) join_0 join_1

private theorem join_7 : scan FullData.ExactInput.hitCheck 92320 160 = true :=
  scan_join (left := 80) (right := 80) join_2 join_3

private theorem join_8 : scan FullData.ExactInput.hitCheck 92480 158 = true :=
  scan_join (left := 80) (right := 78) join_4 join_5

private theorem join_9 : scan FullData.ExactInput.hitCheck 92160 320 = true :=
  scan_join (left := 160) (right := 160) join_6 join_7

private theorem join_10 : scan FullData.ExactInput.hitCheck 92160 478 = true :=
  scan_join (left := 320) (right := 158) join_9 join_8

theorem scanned : scan FullData.ExactInput.hitCheck 92160 478 = true := join_10

#print axioms scanned

end FullData.ExactChecks.Hits.G00096
