import FullData.ExactInput

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace FullData.ExactChecks.RoundTrip.G00019

open Elkies28.FlatLead

private theorem leaf_00 : scan FullData.ExactInput.roundTripCheck 18240 40 = true := by
  decide +kernel

private theorem leaf_01 : scan FullData.ExactInput.roundTripCheck 18280 40 = true := by
  decide +kernel

private theorem leaf_02 : scan FullData.ExactInput.roundTripCheck 18320 40 = true := by
  decide +kernel

private theorem leaf_03 : scan FullData.ExactInput.roundTripCheck 18360 40 = true := by
  decide +kernel

private theorem leaf_04 : scan FullData.ExactInput.roundTripCheck 18400 40 = true := by
  decide +kernel

private theorem leaf_05 : scan FullData.ExactInput.roundTripCheck 18440 40 = true := by
  decide +kernel

private theorem leaf_06 : scan FullData.ExactInput.roundTripCheck 18480 40 = true := by
  decide +kernel

private theorem leaf_07 : scan FullData.ExactInput.roundTripCheck 18520 40 = true := by
  decide +kernel

private theorem leaf_08 : scan FullData.ExactInput.roundTripCheck 18560 40 = true := by
  decide +kernel

private theorem leaf_09 : scan FullData.ExactInput.roundTripCheck 18600 40 = true := by
  decide +kernel

private theorem leaf_10 : scan FullData.ExactInput.roundTripCheck 18640 40 = true := by
  decide +kernel

private theorem leaf_11 : scan FullData.ExactInput.roundTripCheck 18680 40 = true := by
  decide +kernel

private theorem leaf_12 : scan FullData.ExactInput.roundTripCheck 18720 40 = true := by
  decide +kernel

private theorem leaf_13 : scan FullData.ExactInput.roundTripCheck 18760 40 = true := by
  decide +kernel

private theorem leaf_14 : scan FullData.ExactInput.roundTripCheck 18800 40 = true := by
  decide +kernel

private theorem leaf_15 : scan FullData.ExactInput.roundTripCheck 18840 40 = true := by
  decide +kernel

private theorem leaf_16 : scan FullData.ExactInput.roundTripCheck 18880 40 = true := by
  decide +kernel

private theorem leaf_17 : scan FullData.ExactInput.roundTripCheck 18920 40 = true := by
  decide +kernel

private theorem leaf_18 : scan FullData.ExactInput.roundTripCheck 18960 40 = true := by
  decide +kernel

private theorem leaf_19 : scan FullData.ExactInput.roundTripCheck 19000 40 = true := by
  decide +kernel

private theorem leaf_20 : scan FullData.ExactInput.roundTripCheck 19040 40 = true := by
  decide +kernel

private theorem leaf_21 : scan FullData.ExactInput.roundTripCheck 19080 40 = true := by
  decide +kernel

private theorem leaf_22 : scan FullData.ExactInput.roundTripCheck 19120 40 = true := by
  decide +kernel

private theorem leaf_23 : scan FullData.ExactInput.roundTripCheck 19160 40 = true := by
  decide +kernel

private theorem join_0 : scan FullData.ExactInput.roundTripCheck 18240 80 = true :=
  scan_join (left := 40) (right := 40) leaf_00 leaf_01

private theorem join_1 : scan FullData.ExactInput.roundTripCheck 18320 80 = true :=
  scan_join (left := 40) (right := 40) leaf_02 leaf_03

private theorem join_2 : scan FullData.ExactInput.roundTripCheck 18400 80 = true :=
  scan_join (left := 40) (right := 40) leaf_04 leaf_05

private theorem join_3 : scan FullData.ExactInput.roundTripCheck 18480 80 = true :=
  scan_join (left := 40) (right := 40) leaf_06 leaf_07

private theorem join_4 : scan FullData.ExactInput.roundTripCheck 18560 80 = true :=
  scan_join (left := 40) (right := 40) leaf_08 leaf_09

private theorem join_5 : scan FullData.ExactInput.roundTripCheck 18640 80 = true :=
  scan_join (left := 40) (right := 40) leaf_10 leaf_11

private theorem join_6 : scan FullData.ExactInput.roundTripCheck 18720 80 = true :=
  scan_join (left := 40) (right := 40) leaf_12 leaf_13

private theorem join_7 : scan FullData.ExactInput.roundTripCheck 18800 80 = true :=
  scan_join (left := 40) (right := 40) leaf_14 leaf_15

private theorem join_8 : scan FullData.ExactInput.roundTripCheck 18880 80 = true :=
  scan_join (left := 40) (right := 40) leaf_16 leaf_17

private theorem join_9 : scan FullData.ExactInput.roundTripCheck 18960 80 = true :=
  scan_join (left := 40) (right := 40) leaf_18 leaf_19

private theorem join_10 : scan FullData.ExactInput.roundTripCheck 19040 80 = true :=
  scan_join (left := 40) (right := 40) leaf_20 leaf_21

private theorem join_11 : scan FullData.ExactInput.roundTripCheck 19120 80 = true :=
  scan_join (left := 40) (right := 40) leaf_22 leaf_23

private theorem join_12 : scan FullData.ExactInput.roundTripCheck 18240 160 = true :=
  scan_join (left := 80) (right := 80) join_0 join_1

private theorem join_13 : scan FullData.ExactInput.roundTripCheck 18400 160 = true :=
  scan_join (left := 80) (right := 80) join_2 join_3

private theorem join_14 : scan FullData.ExactInput.roundTripCheck 18560 160 = true :=
  scan_join (left := 80) (right := 80) join_4 join_5

private theorem join_15 : scan FullData.ExactInput.roundTripCheck 18720 160 = true :=
  scan_join (left := 80) (right := 80) join_6 join_7

private theorem join_16 : scan FullData.ExactInput.roundTripCheck 18880 160 = true :=
  scan_join (left := 80) (right := 80) join_8 join_9

private theorem join_17 : scan FullData.ExactInput.roundTripCheck 19040 160 = true :=
  scan_join (left := 80) (right := 80) join_10 join_11

private theorem join_18 : scan FullData.ExactInput.roundTripCheck 18240 320 = true :=
  scan_join (left := 160) (right := 160) join_12 join_13

private theorem join_19 : scan FullData.ExactInput.roundTripCheck 18560 320 = true :=
  scan_join (left := 160) (right := 160) join_14 join_15

private theorem join_20 : scan FullData.ExactInput.roundTripCheck 18880 320 = true :=
  scan_join (left := 160) (right := 160) join_16 join_17

private theorem join_21 : scan FullData.ExactInput.roundTripCheck 18240 640 = true :=
  scan_join (left := 320) (right := 320) join_18 join_19

private theorem join_22 : scan FullData.ExactInput.roundTripCheck 18240 960 = true :=
  scan_join (left := 640) (right := 320) join_21 join_20

theorem scanned : scan FullData.ExactInput.roundTripCheck 18240 960 = true := join_22

#print axioms scanned

end FullData.ExactChecks.RoundTrip.G00019
