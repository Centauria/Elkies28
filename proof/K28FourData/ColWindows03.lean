import K28FourData.RowWindows
import K28FourData.Col096
import K28FourData.Col097
import K28FourData.Col098
import K28FourData.Col099
import K28FourData.Col100
import K28FourData.Col101
import K28FourData.Col102
import K28FourData.Col103
import K28FourData.Col104
import K28FourData.Col105
import K28FourData.Col106
import K28FourData.Col107
import K28FourData.Col108
import K28FourData.Col109
import K28FourData.Col110
import K28FourData.Col111
import K28FourData.Col112
import K28FourData.Col113
import K28FourData.Col114
import K28FourData.Col115
import K28FourData.Col116
import K28FourData.Col117
import K28FourData.Col118
import K28FourData.Col119
import K28FourData.Col120
import K28FourData.Col121
import K28FourData.Col122
import K28FourData.Col123
import K28FourData.Col124
import K28FourData.Col125
import K28FourData.Col126
import K28FourData.Col127

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 18000
set_option maxHeartbeats 0

private theorem j000 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 96 9 5818 :=
  checkedWindow_join (start := 96) (p := 1) (q := 8) (a := 741) (b := 5077) (allCol096 rowsChecked) (allCol097 rowsChecked)
private theorem j001 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 105 16 9478 :=
  checkedWindow_join (start := 105) (p := 8) (q := 8) (a := 4802) (b := 4676) (allCol098 rowsChecked) (allCol099 rowsChecked)
private theorem j002 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 96 25 15296 :=
  checkedWindow_join (start := 96) (p := 9) (q := 16) (a := 5818) (b := 9478) j000 j001
private theorem j003 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 121 16 8677 :=
  checkedWindow_join (start := 121) (p := 8) (q := 8) (a := 4380) (b := 4297) (allCol100 rowsChecked) (allCol101 rowsChecked)
private theorem j004 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 137 16 7684 :=
  checkedWindow_join (start := 137) (p := 8) (q := 8) (a := 3934) (b := 3750) (allCol102 rowsChecked) (allCol103 rowsChecked)
private theorem j005 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 121 32 16361 :=
  checkedWindow_join (start := 121) (p := 16) (q := 16) (a := 8677) (b := 7684) j003 j004
private theorem j006 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 96 57 31657 :=
  checkedWindow_join (start := 96) (p := 25) (q := 32) (a := 15296) (b := 16361) j002 j005
private theorem j007 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 153 16 7136 :=
  checkedWindow_join (start := 153) (p := 8) (q := 8) (a := 3599) (b := 3537) (allCol104 rowsChecked) (allCol105 rowsChecked)
private theorem j008 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 169 16 6493 :=
  checkedWindow_join (start := 169) (p := 8) (q := 8) (a := 3319) (b := 3174) (allCol106 rowsChecked) (allCol107 rowsChecked)
private theorem j009 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 153 32 13629 :=
  checkedWindow_join (start := 153) (p := 16) (q := 16) (a := 7136) (b := 6493) j007 j008
private theorem j010 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 185 16 6269 :=
  checkedWindow_join (start := 185) (p := 8) (q := 8) (a := 3233) (b := 3036) (allCol108 rowsChecked) (allCol109 rowsChecked)
private theorem j011 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 201 22 7697 :=
  checkedWindow_join (start := 201) (p := 9) (q := 13) (a := 3275) (b := 4422) (allCol110 rowsChecked) (allCol111 rowsChecked)
private theorem j012 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 185 38 13966 :=
  checkedWindow_join (start := 185) (p := 16) (q := 22) (a := 6269) (b := 7697) j010 j011
private theorem j013 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 153 70 27595 :=
  checkedWindow_join (start := 153) (p := 32) (q := 38) (a := 13629) (b := 13966) j009 j012
private theorem j014 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 96 127 59252 :=
  checkedWindow_join (start := 96) (p := 57) (q := 70) (a := 31657) (b := 27595) j006 j013
private theorem j015 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 223 32 10332 :=
  checkedWindow_join (start := 223) (p := 16) (q := 16) (a := 5348) (b := 4984) (allCol112 rowsChecked) (allCol113 rowsChecked)
private theorem j016 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 255 32 8861 :=
  checkedWindow_join (start := 255) (p := 16) (q := 16) (a := 4554) (b := 4307) (allCol114 rowsChecked) (allCol115 rowsChecked)
private theorem j017 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 223 64 19193 :=
  checkedWindow_join (start := 223) (p := 32) (q := 32) (a := 10332) (b := 8861) j015 j016
private theorem j018 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 287 38 9205 :=
  checkedWindow_join (start := 287) (p := 16) (q := 22) (a := 4138) (b := 5067) (allCol116 rowsChecked) (allCol117 rowsChecked)
private theorem j019 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 325 46 9810 :=
  checkedWindow_join (start := 325) (p := 22) (q := 24) (a := 4819) (b := 4991) (allCol118 rowsChecked) (allCol119 rowsChecked)
private theorem j020 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 287 84 19015 :=
  checkedWindow_join (start := 287) (p := 38) (q := 46) (a := 9205) (b := 9810) j018 j019
private theorem j021 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 223 148 38208 :=
  checkedWindow_join (start := 223) (p := 64) (q := 84) (a := 19193) (b := 19015) j017 j020
private theorem j022 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 371 48 9075 :=
  checkedWindow_join (start := 371) (p := 24) (q := 24) (a := 4658) (b := 4417) (allCol120 rowsChecked) (allCol121 rowsChecked)
private theorem j023 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 419 61 10147 :=
  checkedWindow_join (start := 419) (p := 29) (q := 32) (a := 5041) (b := 5106) (allCol122 rowsChecked) (allCol123 rowsChecked)
private theorem j024 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 371 109 19222 :=
  checkedWindow_join (start := 371) (p := 48) (q := 61) (a := 9075) (b := 10147) j022 j023
private theorem j025 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 480 67 9910 :=
  checkedWindow_join (start := 480) (p := 33) (q := 34) (a := 4913) (b := 4997) (allCol124 rowsChecked) (allCol125 rowsChecked)
private theorem j026 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 547 78 10369 :=
  checkedWindow_join (start := 547) (p := 38) (q := 40) (a := 5212) (b := 5157) (allCol126 rowsChecked) (allCol127 rowsChecked)
private theorem j027 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 480 145 20279 :=
  checkedWindow_join (start := 480) (p := 67) (q := 78) (a := 9910) (b := 10369) j025 j026
private theorem j028 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 371 254 39501 :=
  checkedWindow_join (start := 371) (p := 109) (q := 145) (a := 19222) (b := 20279) j024 j027
private theorem j029 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 223 402 77709 :=
  checkedWindow_join (start := 223) (p := 148) (q := 254) (a := 38208) (b := 39501) j021 j028
private theorem j030 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 96 529 136961 :=
  checkedWindow_join (start := 96) (p := 127) (q := 402) (a := 59252) (b := 77709) j014 j029
theorem colWindow03 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 96 529 136961 := j030

end Elkies28.K28FourData
