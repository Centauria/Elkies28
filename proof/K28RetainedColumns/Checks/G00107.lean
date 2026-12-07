import K28RetainedColumns.AllEntriesLogic

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Elkies28.K28RetainedColumns.Checks.G00107

open Elkies28.FlatLead Elkies28.K28RetainedColumns

private theorem leaf_00 : scan rowAllAllowed 102720 40 = true := by
  decide +kernel

private theorem leaf_01 : scan rowAllAllowed 102760 40 = true := by
  decide +kernel

private theorem leaf_02 : scan rowAllAllowed 102800 40 = true := by
  decide +kernel

private theorem leaf_03 : scan rowAllAllowed 102840 40 = true := by
  decide +kernel

private theorem leaf_04 : scan rowAllAllowed 102880 40 = true := by
  decide +kernel

private theorem leaf_05 : scan rowAllAllowed 102920 40 = true := by
  decide +kernel

private theorem leaf_06 : scan rowAllAllowed 102960 40 = true := by
  decide +kernel

private theorem leaf_07 : scan rowAllAllowed 103000 40 = true := by
  decide +kernel

private theorem leaf_08 : scan rowAllAllowed 103040 40 = true := by
  decide +kernel

private theorem leaf_09 : scan rowAllAllowed 103080 40 = true := by
  decide +kernel

private theorem leaf_10 : scan rowAllAllowed 103120 40 = true := by
  decide +kernel

private theorem leaf_11 : scan rowAllAllowed 103160 40 = true := by
  decide +kernel

private theorem leaf_12 : scan rowAllAllowed 103200 40 = true := by
  decide +kernel

private theorem leaf_13 : scan rowAllAllowed 103240 40 = true := by
  decide +kernel

private theorem leaf_14 : scan rowAllAllowed 103280 40 = true := by
  decide +kernel

private theorem leaf_15 : scan rowAllAllowed 103320 40 = true := by
  decide +kernel

private theorem leaf_16 : scan rowAllAllowed 103360 40 = true := by
  decide +kernel

private theorem leaf_17 : scan rowAllAllowed 103400 40 = true := by
  decide +kernel

private theorem leaf_18 : scan rowAllAllowed 103440 40 = true := by
  decide +kernel

private theorem leaf_19 : scan rowAllAllowed 103480 40 = true := by
  decide +kernel

private theorem leaf_20 : scan rowAllAllowed 103520 40 = true := by
  decide +kernel

private theorem leaf_21 : scan rowAllAllowed 103560 40 = true := by
  decide +kernel

private theorem leaf_22 : scan rowAllAllowed 103600 40 = true := by
  decide +kernel

private theorem leaf_23 : scan rowAllAllowed 103640 40 = true := by
  decide +kernel

private theorem join_0 : scan rowAllAllowed 102720 80 = true :=
  scan_join (left := 40) (right := 40) leaf_00 leaf_01

private theorem join_1 : scan rowAllAllowed 102800 80 = true :=
  scan_join (left := 40) (right := 40) leaf_02 leaf_03

private theorem join_2 : scan rowAllAllowed 102880 80 = true :=
  scan_join (left := 40) (right := 40) leaf_04 leaf_05

private theorem join_3 : scan rowAllAllowed 102960 80 = true :=
  scan_join (left := 40) (right := 40) leaf_06 leaf_07

private theorem join_4 : scan rowAllAllowed 103040 80 = true :=
  scan_join (left := 40) (right := 40) leaf_08 leaf_09

private theorem join_5 : scan rowAllAllowed 103120 80 = true :=
  scan_join (left := 40) (right := 40) leaf_10 leaf_11

private theorem join_6 : scan rowAllAllowed 103200 80 = true :=
  scan_join (left := 40) (right := 40) leaf_12 leaf_13

private theorem join_7 : scan rowAllAllowed 103280 80 = true :=
  scan_join (left := 40) (right := 40) leaf_14 leaf_15

private theorem join_8 : scan rowAllAllowed 103360 80 = true :=
  scan_join (left := 40) (right := 40) leaf_16 leaf_17

private theorem join_9 : scan rowAllAllowed 103440 80 = true :=
  scan_join (left := 40) (right := 40) leaf_18 leaf_19

private theorem join_10 : scan rowAllAllowed 103520 80 = true :=
  scan_join (left := 40) (right := 40) leaf_20 leaf_21

private theorem join_11 : scan rowAllAllowed 103600 80 = true :=
  scan_join (left := 40) (right := 40) leaf_22 leaf_23

private theorem join_12 : scan rowAllAllowed 102720 160 = true :=
  scan_join (left := 80) (right := 80) join_0 join_1

private theorem join_13 : scan rowAllAllowed 102880 160 = true :=
  scan_join (left := 80) (right := 80) join_2 join_3

private theorem join_14 : scan rowAllAllowed 103040 160 = true :=
  scan_join (left := 80) (right := 80) join_4 join_5

private theorem join_15 : scan rowAllAllowed 103200 160 = true :=
  scan_join (left := 80) (right := 80) join_6 join_7

private theorem join_16 : scan rowAllAllowed 103360 160 = true :=
  scan_join (left := 80) (right := 80) join_8 join_9

private theorem join_17 : scan rowAllAllowed 103520 160 = true :=
  scan_join (left := 80) (right := 80) join_10 join_11

private theorem join_18 : scan rowAllAllowed 102720 320 = true :=
  scan_join (left := 160) (right := 160) join_12 join_13

private theorem join_19 : scan rowAllAllowed 103040 320 = true :=
  scan_join (left := 160) (right := 160) join_14 join_15

private theorem join_20 : scan rowAllAllowed 103360 320 = true :=
  scan_join (left := 160) (right := 160) join_16 join_17

private theorem join_21 : scan rowAllAllowed 102720 640 = true :=
  scan_join (left := 320) (right := 320) join_18 join_19

private theorem join_22 : scan rowAllAllowed 102720 960 = true :=
  scan_join (left := 640) (right := 320) join_21 join_20

theorem scanned : scan rowAllAllowed 102720 960 = true := join_22

#print axioms scanned

end Elkies28.K28RetainedColumns.Checks.G00107
