import K28RetainedColumns.AllEntriesLogic

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Elkies28.K28RetainedColumns.Checks.G00087

open Elkies28.FlatLead Elkies28.K28RetainedColumns

private theorem leaf_00 : scan rowAllAllowed 83520 40 = true := by
  decide +kernel

private theorem leaf_01 : scan rowAllAllowed 83560 40 = true := by
  decide +kernel

private theorem leaf_02 : scan rowAllAllowed 83600 40 = true := by
  decide +kernel

private theorem leaf_03 : scan rowAllAllowed 83640 40 = true := by
  decide +kernel

private theorem leaf_04 : scan rowAllAllowed 83680 40 = true := by
  decide +kernel

private theorem leaf_05 : scan rowAllAllowed 83720 40 = true := by
  decide +kernel

private theorem leaf_06 : scan rowAllAllowed 83760 40 = true := by
  decide +kernel

private theorem leaf_07 : scan rowAllAllowed 83800 40 = true := by
  decide +kernel

private theorem leaf_08 : scan rowAllAllowed 83840 40 = true := by
  decide +kernel

private theorem leaf_09 : scan rowAllAllowed 83880 40 = true := by
  decide +kernel

private theorem leaf_10 : scan rowAllAllowed 83920 40 = true := by
  decide +kernel

private theorem leaf_11 : scan rowAllAllowed 83960 40 = true := by
  decide +kernel

private theorem leaf_12 : scan rowAllAllowed 84000 40 = true := by
  decide +kernel

private theorem leaf_13 : scan rowAllAllowed 84040 40 = true := by
  decide +kernel

private theorem leaf_14 : scan rowAllAllowed 84080 40 = true := by
  decide +kernel

private theorem leaf_15 : scan rowAllAllowed 84120 40 = true := by
  decide +kernel

private theorem leaf_16 : scan rowAllAllowed 84160 40 = true := by
  decide +kernel

private theorem leaf_17 : scan rowAllAllowed 84200 40 = true := by
  decide +kernel

private theorem leaf_18 : scan rowAllAllowed 84240 40 = true := by
  decide +kernel

private theorem leaf_19 : scan rowAllAllowed 84280 40 = true := by
  decide +kernel

private theorem leaf_20 : scan rowAllAllowed 84320 40 = true := by
  decide +kernel

private theorem leaf_21 : scan rowAllAllowed 84360 40 = true := by
  decide +kernel

private theorem leaf_22 : scan rowAllAllowed 84400 40 = true := by
  decide +kernel

private theorem leaf_23 : scan rowAllAllowed 84440 40 = true := by
  decide +kernel

private theorem join_0 : scan rowAllAllowed 83520 80 = true :=
  scan_join (left := 40) (right := 40) leaf_00 leaf_01

private theorem join_1 : scan rowAllAllowed 83600 80 = true :=
  scan_join (left := 40) (right := 40) leaf_02 leaf_03

private theorem join_2 : scan rowAllAllowed 83680 80 = true :=
  scan_join (left := 40) (right := 40) leaf_04 leaf_05

private theorem join_3 : scan rowAllAllowed 83760 80 = true :=
  scan_join (left := 40) (right := 40) leaf_06 leaf_07

private theorem join_4 : scan rowAllAllowed 83840 80 = true :=
  scan_join (left := 40) (right := 40) leaf_08 leaf_09

private theorem join_5 : scan rowAllAllowed 83920 80 = true :=
  scan_join (left := 40) (right := 40) leaf_10 leaf_11

private theorem join_6 : scan rowAllAllowed 84000 80 = true :=
  scan_join (left := 40) (right := 40) leaf_12 leaf_13

private theorem join_7 : scan rowAllAllowed 84080 80 = true :=
  scan_join (left := 40) (right := 40) leaf_14 leaf_15

private theorem join_8 : scan rowAllAllowed 84160 80 = true :=
  scan_join (left := 40) (right := 40) leaf_16 leaf_17

private theorem join_9 : scan rowAllAllowed 84240 80 = true :=
  scan_join (left := 40) (right := 40) leaf_18 leaf_19

private theorem join_10 : scan rowAllAllowed 84320 80 = true :=
  scan_join (left := 40) (right := 40) leaf_20 leaf_21

private theorem join_11 : scan rowAllAllowed 84400 80 = true :=
  scan_join (left := 40) (right := 40) leaf_22 leaf_23

private theorem join_12 : scan rowAllAllowed 83520 160 = true :=
  scan_join (left := 80) (right := 80) join_0 join_1

private theorem join_13 : scan rowAllAllowed 83680 160 = true :=
  scan_join (left := 80) (right := 80) join_2 join_3

private theorem join_14 : scan rowAllAllowed 83840 160 = true :=
  scan_join (left := 80) (right := 80) join_4 join_5

private theorem join_15 : scan rowAllAllowed 84000 160 = true :=
  scan_join (left := 80) (right := 80) join_6 join_7

private theorem join_16 : scan rowAllAllowed 84160 160 = true :=
  scan_join (left := 80) (right := 80) join_8 join_9

private theorem join_17 : scan rowAllAllowed 84320 160 = true :=
  scan_join (left := 80) (right := 80) join_10 join_11

private theorem join_18 : scan rowAllAllowed 83520 320 = true :=
  scan_join (left := 160) (right := 160) join_12 join_13

private theorem join_19 : scan rowAllAllowed 83840 320 = true :=
  scan_join (left := 160) (right := 160) join_14 join_15

private theorem join_20 : scan rowAllAllowed 84160 320 = true :=
  scan_join (left := 160) (right := 160) join_16 join_17

private theorem join_21 : scan rowAllAllowed 83520 640 = true :=
  scan_join (left := 320) (right := 320) join_18 join_19

private theorem join_22 : scan rowAllAllowed 83520 960 = true :=
  scan_join (left := 640) (right := 320) join_21 join_20

theorem scanned : scan rowAllAllowed 83520 960 = true := join_22

#print axioms scanned

end Elkies28.K28RetainedColumns.Checks.G00087
