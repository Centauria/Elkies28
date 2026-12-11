import K28FourData.RowWindows
import K28FourData.Col032
import K28FourData.Col033
import K28FourData.Col034
import K28FourData.Col035
import K28FourData.Col036
import K28FourData.Col037
import K28FourData.Col038
import K28FourData.Col039
import K28FourData.Col040
import K28FourData.Col041
import K28FourData.Col042
import K28FourData.Col043
import K28FourData.Col044
import K28FourData.Col045
import K28FourData.Col046
import K28FourData.Col047
import K28FourData.Col048
import K28FourData.Col049
import K28FourData.Col050
import K28FourData.Col051
import K28FourData.Col052
import K28FourData.Col053
import K28FourData.Col054
import K28FourData.Col055
import K28FourData.Col056
import K28FourData.Col057
import K28FourData.Col058
import K28FourData.Col059
import K28FourData.Col060
import K28FourData.Col061
import K28FourData.Col062
import K28FourData.Col063

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 18000
set_option maxHeartbeats 0

private theorem j000 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 32 2 3915 :=
  checkedWindow_join (start := 32) (p := 1) (q := 1) (a := 1933) (b := 1982) (allCol032 rowsChecked) (allCol033 rowsChecked)
private theorem j001 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 34 2 3864 :=
  checkedWindow_join (start := 34) (p := 1) (q := 1) (a := 2111) (b := 1753) (allCol034 rowsChecked) (allCol035 rowsChecked)
private theorem j002 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 32 4 7779 :=
  checkedWindow_join (start := 32) (p := 2) (q := 2) (a := 3915) (b := 3864) j000 j001
private theorem j003 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 36 2 3521 :=
  checkedWindow_join (start := 36) (p := 1) (q := 1) (a := 1786) (b := 1735) (allCol036 rowsChecked) (allCol037 rowsChecked)
private theorem j004 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 38 2 3379 :=
  checkedWindow_join (start := 38) (p := 1) (q := 1) (a := 1686) (b := 1693) (allCol038 rowsChecked) (allCol039 rowsChecked)
private theorem j005 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 36 4 6900 :=
  checkedWindow_join (start := 36) (p := 2) (q := 2) (a := 3521) (b := 3379) j003 j004
private theorem j006 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 32 8 14679 :=
  checkedWindow_join (start := 32) (p := 4) (q := 4) (a := 7779) (b := 6900) j002 j005
private theorem j007 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 40 2 3432 :=
  checkedWindow_join (start := 40) (p := 1) (q := 1) (a := 1741) (b := 1691) (allCol040 rowsChecked) (allCol041 rowsChecked)
private theorem j008 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 42 2 3105 :=
  checkedWindow_join (start := 42) (p := 1) (q := 1) (a := 1610) (b := 1495) (allCol042 rowsChecked) (allCol043 rowsChecked)
private theorem j009 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 40 4 6537 :=
  checkedWindow_join (start := 40) (p := 2) (q := 2) (a := 3432) (b := 3105) j007 j008
private theorem j010 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 44 2 2754 :=
  checkedWindow_join (start := 44) (p := 1) (q := 1) (a := 1423) (b := 1331) (allCol044 rowsChecked) (allCol045 rowsChecked)
private theorem j011 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 46 2 2628 :=
  checkedWindow_join (start := 46) (p := 1) (q := 1) (a := 1356) (b := 1272) (allCol046 rowsChecked) (allCol047 rowsChecked)
private theorem j012 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 44 4 5382 :=
  checkedWindow_join (start := 44) (p := 2) (q := 2) (a := 2754) (b := 2628) j010 j011
private theorem j013 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 40 8 11919 :=
  checkedWindow_join (start := 40) (p := 4) (q := 4) (a := 6537) (b := 5382) j009 j012
private theorem j014 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 32 16 26598 :=
  checkedWindow_join (start := 32) (p := 8) (q := 8) (a := 14679) (b := 11919) j006 j013
private theorem j015 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 48 2 2424 :=
  checkedWindow_join (start := 48) (p := 1) (q := 1) (a := 1231) (b := 1193) (allCol048 rowsChecked) (allCol049 rowsChecked)
private theorem j016 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 50 2 2368 :=
  checkedWindow_join (start := 50) (p := 1) (q := 1) (a := 1223) (b := 1145) (allCol050 rowsChecked) (allCol051 rowsChecked)
private theorem j017 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 48 4 4792 :=
  checkedWindow_join (start := 48) (p := 2) (q := 2) (a := 2424) (b := 2368) j015 j016
private theorem j018 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 52 2 2271 :=
  checkedWindow_join (start := 52) (p := 1) (q := 1) (a := 1152) (b := 1119) (allCol052 rowsChecked) (allCol053 rowsChecked)
private theorem j019 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 54 2 2152 :=
  checkedWindow_join (start := 54) (p := 1) (q := 1) (a := 1078) (b := 1074) (allCol054 rowsChecked) (allCol055 rowsChecked)
private theorem j020 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 52 4 4423 :=
  checkedWindow_join (start := 52) (p := 2) (q := 2) (a := 2271) (b := 2152) j018 j019
private theorem j021 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 48 8 9215 :=
  checkedWindow_join (start := 48) (p := 4) (q := 4) (a := 4792) (b := 4423) j017 j020
private theorem j022 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 56 2 2134 :=
  checkedWindow_join (start := 56) (p := 1) (q := 1) (a := 1041) (b := 1093) (allCol056 rowsChecked) (allCol057 rowsChecked)
private theorem j023 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 58 2 2155 :=
  checkedWindow_join (start := 58) (p := 1) (q := 1) (a := 1112) (b := 1043) (allCol058 rowsChecked) (allCol059 rowsChecked)
private theorem j024 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 56 4 4289 :=
  checkedWindow_join (start := 56) (p := 2) (q := 2) (a := 2134) (b := 2155) j022 j023
private theorem j025 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 60 2 1977 :=
  checkedWindow_join (start := 60) (p := 1) (q := 1) (a := 968) (b := 1009) (allCol060 rowsChecked) (allCol061 rowsChecked)
private theorem j026 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 62 2 2045 :=
  checkedWindow_join (start := 62) (p := 1) (q := 1) (a := 1063) (b := 982) (allCol062 rowsChecked) (allCol063 rowsChecked)
private theorem j027 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 60 4 4022 :=
  checkedWindow_join (start := 60) (p := 2) (q := 2) (a := 1977) (b := 2045) j025 j026
private theorem j028 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 56 8 8311 :=
  checkedWindow_join (start := 56) (p := 4) (q := 4) (a := 4289) (b := 4022) j024 j027
private theorem j029 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 48 16 17526 :=
  checkedWindow_join (start := 48) (p := 8) (q := 8) (a := 9215) (b := 8311) j021 j028
private theorem j030 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 32 32 44124 :=
  checkedWindow_join (start := 32) (p := 16) (q := 16) (a := 26598) (b := 17526) j014 j029
theorem colWindow01 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 32 32 44124 := j030

end Elkies28.K28FourData
