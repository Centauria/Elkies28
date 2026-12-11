import K28FourData.RowWindows
import K28FourData.Col128
import K28FourData.Col129
import K28FourData.Col130
import K28FourData.Col131
import K28FourData.Col132
import K28FourData.Col133
import K28FourData.Col134
import K28FourData.Col135
import K28FourData.Col136
import K28FourData.Col137
import K28FourData.Col138
import K28FourData.Col139
import K28FourData.Col140
import K28FourData.Col141
import K28FourData.Col142
import K28FourData.Col143
import K28FourData.Col144
import K28FourData.Col145
import K28FourData.Col146
import K28FourData.Col147
import K28FourData.Col148
import K28FourData.Col149
import K28FourData.Col150
import K28FourData.Col151
import K28FourData.Col152
import K28FourData.Col153
import K28FourData.Col154
import K28FourData.Col155
import K28FourData.Col156
import K28FourData.Col157
import K28FourData.Col158
import K28FourData.Col159

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 18000
set_option maxHeartbeats 0

private theorem j000 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 625 90 10399 :=
  checkedWindow_join (start := 625) (p := 43) (q := 47) (a := 5082) (b := 5317) (allCol128 rowsChecked) (allCol129 rowsChecked)
private theorem j001 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 715 99 10441 :=
  checkedWindow_join (start := 715) (p := 49) (q := 50) (a := 5311) (b := 5130) (allCol130 rowsChecked) (allCol131 rowsChecked)
private theorem j002 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 625 189 20840 :=
  checkedWindow_join (start := 625) (p := 90) (q := 99) (a := 10399) (b := 10441) j000 j001
private theorem j003 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 814 107 10394 :=
  checkedWindow_join (start := 814) (p := 53) (q := 54) (a := 5209) (b := 5185) (allCol132 rowsChecked) (allCol133 rowsChecked)
private theorem j004 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 921 120 10515 :=
  checkedWindow_join (start := 921) (p := 58) (q := 62) (a := 5221) (b := 5294) (allCol134 rowsChecked) (allCol135 rowsChecked)
private theorem j005 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 814 227 20909 :=
  checkedWindow_join (start := 814) (p := 107) (q := 120) (a := 10394) (b := 10515) j003 j004
private theorem j006 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 625 416 41749 :=
  checkedWindow_join (start := 625) (p := 189) (q := 227) (a := 20840) (b := 20909) j002 j005
private theorem j007 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1041 135 10615 :=
  checkedWindow_join (start := 1041) (p := 66) (q := 69) (a := 5270) (b := 5345) (allCol136 rowsChecked) (allCol137 rowsChecked)
private theorem j008 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1176 148 10554 :=
  checkedWindow_join (start := 1176) (p := 72) (q := 76) (a := 5235) (b := 5319) (allCol138 rowsChecked) (allCol139 rowsChecked)
private theorem j009 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1041 283 21169 :=
  checkedWindow_join (start := 1041) (p := 135) (q := 148) (a := 10615) (b := 10554) j007 j008
private theorem j010 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1324 168 10672 :=
  checkedWindow_join (start := 1324) (p := 82) (q := 86) (a := 5306) (b := 5366) (allCol140 rowsChecked) (allCol141 rowsChecked)
private theorem j011 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1492 188 10889 :=
  checkedWindow_join (start := 1492) (p := 93) (q := 95) (a := 5513) (b := 5376) (allCol142 rowsChecked) (allCol143 rowsChecked)
private theorem j012 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1324 356 21561 :=
  checkedWindow_join (start := 1324) (p := 168) (q := 188) (a := 10672) (b := 10889) j010 j011
private theorem j013 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1041 639 42730 :=
  checkedWindow_join (start := 1041) (p := 283) (q := 356) (a := 21169) (b := 21561) j009 j012
private theorem j014 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 625 1055 84479 :=
  checkedWindow_join (start := 625) (p := 416) (q := 639) (a := 41749) (b := 42730) j006 j013
private theorem j015 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1680 210 10877 :=
  checkedWindow_join (start := 1680) (p := 101) (q := 109) (a := 5435) (b := 5442) (allCol144 rowsChecked) (allCol145 rowsChecked)
private theorem j016 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1890 232 10954 :=
  checkedWindow_join (start := 1890) (p := 112) (q := 120) (a := 5428) (b := 5526) (allCol146 rowsChecked) (allCol147 rowsChecked)
private theorem j017 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1680 442 21831 :=
  checkedWindow_join (start := 1680) (p := 210) (q := 232) (a := 10877) (b := 10954) j015 j016
private theorem j018 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 2122 252 10833 :=
  checkedWindow_join (start := 2122) (p := 122) (q := 130) (a := 5394) (b := 5439) (allCol148 rowsChecked) (allCol149 rowsChecked)
private theorem j019 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 2374 275 10925 :=
  checkedWindow_join (start := 2374) (p := 137) (q := 138) (a := 5494) (b := 5431) (allCol150 rowsChecked) (allCol151 rowsChecked)
private theorem j020 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 2122 527 21758 :=
  checkedWindow_join (start := 2122) (p := 252) (q := 275) (a := 10833) (b := 10925) j018 j019
private theorem j021 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1680 969 43589 :=
  checkedWindow_join (start := 1680) (p := 442) (q := 527) (a := 21831) (b := 21758) j017 j020
private theorem j022 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 2649 304 10986 :=
  checkedWindow_join (start := 2649) (p := 146) (q := 158) (a := 5482) (b := 5504) (allCol152 rowsChecked) (allCol153 rowsChecked)
private theorem j023 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 2953 341 11079 :=
  checkedWindow_join (start := 2953) (p := 169) (q := 172) (a := 5531) (b := 5548) (allCol154 rowsChecked) (allCol155 rowsChecked)
private theorem j024 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 2649 645 22065 :=
  checkedWindow_join (start := 2649) (p := 304) (q := 341) (a := 10986) (b := 11079) j022 j023
private theorem j025 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 3294 380 11020 :=
  checkedWindow_join (start := 3294) (p := 187) (q := 193) (a := 5516) (b := 5504) (allCol156 rowsChecked) (allCol157 rowsChecked)
private theorem j026 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 3674 417 11083 :=
  checkedWindow_join (start := 3674) (p := 201) (q := 216) (a := 5529) (b := 5554) (allCol158 rowsChecked) (allCol159 rowsChecked)
private theorem j027 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 3294 797 22103 :=
  checkedWindow_join (start := 3294) (p := 380) (q := 417) (a := 11020) (b := 11083) j025 j026
private theorem j028 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 2649 1442 44168 :=
  checkedWindow_join (start := 2649) (p := 645) (q := 797) (a := 22065) (b := 22103) j024 j027
private theorem j029 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 1680 2411 87757 :=
  checkedWindow_join (start := 1680) (p := 969) (q := 1442) (a := 43589) (b := 44168) j021 j028
private theorem j030 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 625 3466 172236 :=
  checkedWindow_join (start := 625) (p := 1055) (q := 2411) (a := 84479) (b := 87757) j014 j029
theorem colWindow04 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 625 3466 172236 := j030

end Elkies28.K28FourData
