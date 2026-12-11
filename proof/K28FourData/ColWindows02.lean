import K28FourData.RowWindows
import K28FourData.Col064
import K28FourData.Col065
import K28FourData.Col066
import K28FourData.Col067
import K28FourData.Col068
import K28FourData.Col069
import K28FourData.Col070
import K28FourData.Col071
import K28FourData.Col072
import K28FourData.Col073
import K28FourData.Col074
import K28FourData.Col075
import K28FourData.Col076
import K28FourData.Col077
import K28FourData.Col078
import K28FourData.Col079
import K28FourData.Col080
import K28FourData.Col081
import K28FourData.Col082
import K28FourData.Col083
import K28FourData.Col084
import K28FourData.Col085
import K28FourData.Col086
import K28FourData.Col087
import K28FourData.Col088
import K28FourData.Col089
import K28FourData.Col090
import K28FourData.Col091
import K28FourData.Col092
import K28FourData.Col093
import K28FourData.Col094
import K28FourData.Col095

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 18000
set_option maxHeartbeats 0

private theorem j000 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 64 2 1983 :=
  checkedWindow_join (start := 64) (p := 1) (q := 1) (a := 1027) (b := 956) (allCol064 rowsChecked) (allCol065 rowsChecked)
private theorem j001 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 66 2 1893 :=
  checkedWindow_join (start := 66) (p := 1) (q := 1) (a := 922) (b := 971) (allCol066 rowsChecked) (allCol067 rowsChecked)
private theorem j002 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 64 4 3876 :=
  checkedWindow_join (start := 64) (p := 2) (q := 2) (a := 1983) (b := 1893) j000 j001
private theorem j003 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 68 2 1877 :=
  checkedWindow_join (start := 68) (p := 1) (q := 1) (a := 962) (b := 915) (allCol068 rowsChecked) (allCol069 rowsChecked)
private theorem j004 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 70 2 1728 :=
  checkedWindow_join (start := 70) (p := 1) (q := 1) (a := 874) (b := 854) (allCol070 rowsChecked) (allCol071 rowsChecked)
private theorem j005 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 68 4 3605 :=
  checkedWindow_join (start := 68) (p := 2) (q := 2) (a := 1877) (b := 1728) j003 j004
private theorem j006 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 64 8 7481 :=
  checkedWindow_join (start := 64) (p := 4) (q := 4) (a := 3876) (b := 3605) j002 j005
private theorem j007 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 72 2 1745 :=
  checkedWindow_join (start := 72) (p := 1) (q := 1) (a := 869) (b := 876) (allCol072 rowsChecked) (allCol073 rowsChecked)
private theorem j008 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 74 2 1726 :=
  checkedWindow_join (start := 74) (p := 1) (q := 1) (a := 844) (b := 882) (allCol074 rowsChecked) (allCol075 rowsChecked)
private theorem j009 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 72 4 3471 :=
  checkedWindow_join (start := 72) (p := 2) (q := 2) (a := 1745) (b := 1726) j007 j008
private theorem j010 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 76 2 1693 :=
  checkedWindow_join (start := 76) (p := 1) (q := 1) (a := 878) (b := 815) (allCol076 rowsChecked) (allCol077 rowsChecked)
private theorem j011 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 78 2 1627 :=
  checkedWindow_join (start := 78) (p := 1) (q := 1) (a := 818) (b := 809) (allCol078 rowsChecked) (allCol079 rowsChecked)
private theorem j012 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 76 4 3320 :=
  checkedWindow_join (start := 76) (p := 2) (q := 2) (a := 1693) (b := 1627) j010 j011
private theorem j013 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 72 8 6791 :=
  checkedWindow_join (start := 72) (p := 4) (q := 4) (a := 3471) (b := 3320) j009 j012
private theorem j014 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 64 16 14272 :=
  checkedWindow_join (start := 64) (p := 8) (q := 8) (a := 7481) (b := 6791) j006 j013
private theorem j015 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 80 2 1574 :=
  checkedWindow_join (start := 80) (p := 1) (q := 1) (a := 784) (b := 790) (allCol080 rowsChecked) (allCol081 rowsChecked)
private theorem j016 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 82 2 1606 :=
  checkedWindow_join (start := 82) (p := 1) (q := 1) (a := 788) (b := 818) (allCol082 rowsChecked) (allCol083 rowsChecked)
private theorem j017 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 80 4 3180 :=
  checkedWindow_join (start := 80) (p := 2) (q := 2) (a := 1574) (b := 1606) j015 j016
private theorem j018 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 84 2 1616 :=
  checkedWindow_join (start := 84) (p := 1) (q := 1) (a := 843) (b := 773) (allCol084 rowsChecked) (allCol085 rowsChecked)
private theorem j019 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 86 2 1499 :=
  checkedWindow_join (start := 86) (p := 1) (q := 1) (a := 719) (b := 780) (allCol086 rowsChecked) (allCol087 rowsChecked)
private theorem j020 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 84 4 3115 :=
  checkedWindow_join (start := 84) (p := 2) (q := 2) (a := 1616) (b := 1499) j018 j019
private theorem j021 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 80 8 6295 :=
  checkedWindow_join (start := 80) (p := 4) (q := 4) (a := 3180) (b := 3115) j017 j020
private theorem j022 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 88 2 1469 :=
  checkedWindow_join (start := 88) (p := 1) (q := 1) (a := 710) (b := 759) (allCol088 rowsChecked) (allCol089 rowsChecked)
private theorem j023 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 90 2 1512 :=
  checkedWindow_join (start := 90) (p := 1) (q := 1) (a := 781) (b := 731) (allCol090 rowsChecked) (allCol091 rowsChecked)
private theorem j024 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 88 4 2981 :=
  checkedWindow_join (start := 88) (p := 2) (q := 2) (a := 1469) (b := 1512) j022 j023
private theorem j025 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 92 2 1429 :=
  checkedWindow_join (start := 92) (p := 1) (q := 1) (a := 646) (b := 783) (allCol092 rowsChecked) (allCol093 rowsChecked)
private theorem j026 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 94 2 1484 :=
  checkedWindow_join (start := 94) (p := 1) (q := 1) (a := 738) (b := 746) (allCol094 rowsChecked) (allCol095 rowsChecked)
private theorem j027 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 92 4 2913 :=
  checkedWindow_join (start := 92) (p := 2) (q := 2) (a := 1429) (b := 1484) j025 j026
private theorem j028 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 88 8 5894 :=
  checkedWindow_join (start := 88) (p := 4) (q := 4) (a := 2981) (b := 2913) j024 j027
private theorem j029 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 80 16 12189 :=
  checkedWindow_join (start := 80) (p := 8) (q := 8) (a := 6295) (b := 5894) j021 j028
private theorem j030 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 64 32 26461 :=
  checkedWindow_join (start := 64) (p := 16) (q := 16) (a := 14272) (b := 12189) j014 j029
theorem colWindow02 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 64 32 26461 := j030

end Elkies28.K28FourData
