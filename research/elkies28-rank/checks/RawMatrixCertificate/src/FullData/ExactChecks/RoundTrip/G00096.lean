import FullData.ExactInput

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace FullData.ExactChecks.RoundTrip.G00096

open Elkies28.FlatLead

private theorem leaf_00 : scan FullData.ExactInput.roundTripCheck 92160 40 = true := by
  decide +kernel

private theorem leaf_01 : scan FullData.ExactInput.roundTripCheck 92200 40 = true := by
  decide +kernel

private theorem leaf_02 : scan FullData.ExactInput.roundTripCheck 92240 40 = true := by
  decide +kernel

private theorem leaf_03 : scan FullData.ExactInput.roundTripCheck 92280 40 = true := by
  decide +kernel

private theorem leaf_04 : scan FullData.ExactInput.roundTripCheck 92320 40 = true := by
  decide +kernel

private theorem leaf_05 : scan FullData.ExactInput.roundTripCheck 92360 40 = true := by
  decide +kernel

private theorem leaf_06 : scan FullData.ExactInput.roundTripCheck 92400 40 = true := by
  decide +kernel

private theorem leaf_07 : scan FullData.ExactInput.roundTripCheck 92440 40 = true := by
  decide +kernel

private theorem leaf_08 : scan FullData.ExactInput.roundTripCheck 92480 40 = true := by
  decide +kernel

private theorem leaf_09 : scan FullData.ExactInput.roundTripCheck 92520 40 = true := by
  decide +kernel

private theorem leaf_10 : scan FullData.ExactInput.roundTripCheck 92560 40 = true := by
  decide +kernel

private theorem leaf_11 : scan FullData.ExactInput.roundTripCheck 92600 40 = true := by
  decide +kernel

private theorem leaf_12 : scan FullData.ExactInput.roundTripCheck 92640 40 = true := by
  decide +kernel

private theorem leaf_13 : scan FullData.ExactInput.roundTripCheck 92680 40 = true := by
  decide +kernel

private theorem leaf_14 : scan FullData.ExactInput.roundTripCheck 92720 40 = true := by
  decide +kernel

private theorem leaf_15 : scan FullData.ExactInput.roundTripCheck 92760 40 = true := by
  decide +kernel

private theorem leaf_16 : scan FullData.ExactInput.roundTripCheck 92800 40 = true := by
  decide +kernel

private theorem leaf_17 : scan FullData.ExactInput.roundTripCheck 92840 40 = true := by
  decide +kernel

private theorem leaf_18 : scan FullData.ExactInput.roundTripCheck 92880 40 = true := by
  decide +kernel

private theorem leaf_19 : scan FullData.ExactInput.roundTripCheck 92920 25 = true := by
  decide +kernel

private theorem join_0 : scan FullData.ExactInput.roundTripCheck 92160 80 = true :=
  scan_join (left := 40) (right := 40) leaf_00 leaf_01

private theorem join_1 : scan FullData.ExactInput.roundTripCheck 92240 80 = true :=
  scan_join (left := 40) (right := 40) leaf_02 leaf_03

private theorem join_2 : scan FullData.ExactInput.roundTripCheck 92320 80 = true :=
  scan_join (left := 40) (right := 40) leaf_04 leaf_05

private theorem join_3 : scan FullData.ExactInput.roundTripCheck 92400 80 = true :=
  scan_join (left := 40) (right := 40) leaf_06 leaf_07

private theorem join_4 : scan FullData.ExactInput.roundTripCheck 92480 80 = true :=
  scan_join (left := 40) (right := 40) leaf_08 leaf_09

private theorem join_5 : scan FullData.ExactInput.roundTripCheck 92560 80 = true :=
  scan_join (left := 40) (right := 40) leaf_10 leaf_11

private theorem join_6 : scan FullData.ExactInput.roundTripCheck 92640 80 = true :=
  scan_join (left := 40) (right := 40) leaf_12 leaf_13

private theorem join_7 : scan FullData.ExactInput.roundTripCheck 92720 80 = true :=
  scan_join (left := 40) (right := 40) leaf_14 leaf_15

private theorem join_8 : scan FullData.ExactInput.roundTripCheck 92800 80 = true :=
  scan_join (left := 40) (right := 40) leaf_16 leaf_17

private theorem join_9 : scan FullData.ExactInput.roundTripCheck 92880 65 = true :=
  scan_join (left := 40) (right := 25) leaf_18 leaf_19

private theorem join_10 : scan FullData.ExactInput.roundTripCheck 92160 160 = true :=
  scan_join (left := 80) (right := 80) join_0 join_1

private theorem join_11 : scan FullData.ExactInput.roundTripCheck 92320 160 = true :=
  scan_join (left := 80) (right := 80) join_2 join_3

private theorem join_12 : scan FullData.ExactInput.roundTripCheck 92480 160 = true :=
  scan_join (left := 80) (right := 80) join_4 join_5

private theorem join_13 : scan FullData.ExactInput.roundTripCheck 92640 160 = true :=
  scan_join (left := 80) (right := 80) join_6 join_7

private theorem join_14 : scan FullData.ExactInput.roundTripCheck 92800 145 = true :=
  scan_join (left := 80) (right := 65) join_8 join_9

private theorem join_15 : scan FullData.ExactInput.roundTripCheck 92160 320 = true :=
  scan_join (left := 160) (right := 160) join_10 join_11

private theorem join_16 : scan FullData.ExactInput.roundTripCheck 92480 320 = true :=
  scan_join (left := 160) (right := 160) join_12 join_13

private theorem join_17 : scan FullData.ExactInput.roundTripCheck 92160 640 = true :=
  scan_join (left := 320) (right := 320) join_15 join_16

private theorem join_18 : scan FullData.ExactInput.roundTripCheck 92160 785 = true :=
  scan_join (left := 640) (right := 145) join_17 join_14

theorem scanned : scan FullData.ExactInput.roundTripCheck 92160 785 = true := join_18

#print axioms scanned

end FullData.ExactChecks.RoundTrip.G00096
