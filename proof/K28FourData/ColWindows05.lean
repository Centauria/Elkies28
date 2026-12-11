import K28FourData.RowWindows
import K28FourData.Col160
import K28FourData.Col161
import K28FourData.Col162
import K28FourData.Col163
import K28FourData.Col164
import K28FourData.Col165
import K28FourData.Col166
import K28FourData.Col167
import K28FourData.Col168
import K28FourData.Col169
import K28FourData.Col170
import K28FourData.Col171
import K28FourData.Col172
import K28FourData.Col173
import K28FourData.Col174
import K28FourData.Col175
import K28FourData.Col176
import K28FourData.Col177
import K28FourData.Col178
import K28FourData.Col179
import K28FourData.Col180
import K28FourData.Col181
import K28FourData.Col182
import K28FourData.Col183
import K28FourData.Col184
import K28FourData.Col185
import K28FourData.Col186
import K28FourData.Col187
import K28FourData.Col188
import K28FourData.Col189
import K28FourData.Col190
import K28FourData.Col191

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 18000
set_option maxHeartbeats 0

private theorem j000 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 4091 449 11030 :=
  checkedWindow_join (start := 4091) (p := 219) (q := 230) (a := 5519) (b := 5511) (allCol160 rowsChecked) (allCol161 rowsChecked)
private theorem j001 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 4540 485 11096 :=
  checkedWindow_join (start := 4540) (p := 239) (q := 246) (a := 5553) (b := 5543) (allCol162 rowsChecked) (allCol163 rowsChecked)
private theorem j002 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 4091 934 22126 :=
  checkedWindow_join (start := 4091) (p := 449) (q := 485) (a := 11030) (b := 11096) j000 j001
private theorem j003 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 5025 528 11093 :=
  checkedWindow_join (start := 5025) (p := 252) (q := 276) (a := 5534) (b := 5559) (allCol164 rowsChecked) (allCol165 rowsChecked)
private theorem j004 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 5553 573 11166 :=
  checkedWindow_join (start := 5553) (p := 275) (q := 298) (a := 5581) (b := 5585) (allCol166 rowsChecked) (allCol167 rowsChecked)
private theorem j005 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 5025 1101 22259 :=
  checkedWindow_join (start := 5025) (p := 528) (q := 573) (a := 11093) (b := 11166) j003 j004
private theorem j006 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 4091 2035 44385 :=
  checkedWindow_join (start := 4091) (p := 934) (q := 1101) (a := 22126) (b := 22259) j002 j005
private theorem j007 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 6126 625 11118 :=
  checkedWindow_join (start := 6126) (p := 308) (q := 317) (a := 5561) (b := 5557) (allCol168 rowsChecked) (allCol169 rowsChecked)
private theorem j008 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 6751 674 11114 :=
  checkedWindow_join (start := 6751) (p := 328) (q := 346) (a := 5543) (b := 5571) (allCol170 rowsChecked) (allCol171 rowsChecked)
private theorem j009 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 6126 1299 22232 :=
  checkedWindow_join (start := 6126) (p := 625) (q := 674) (a := 11118) (b := 11114) j007 j008
private theorem j010 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 7425 724 11165 :=
  checkedWindow_join (start := 7425) (p := 357) (q := 367) (a := 5584) (b := 5581) (allCol172 rowsChecked) (allCol173 rowsChecked)
private theorem j011 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 8149 794 11182 :=
  checkedWindow_join (start := 8149) (p := 382) (q := 412) (a := 5597) (b := 5585) (allCol174 rowsChecked) (allCol175 rowsChecked)
private theorem j012 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 7425 1518 22347 :=
  checkedWindow_join (start := 7425) (p := 724) (q := 794) (a := 11165) (b := 11182) j010 j011
private theorem j013 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 6126 2817 44579 :=
  checkedWindow_join (start := 6126) (p := 1299) (q := 1518) (a := 22232) (b := 22347) j009 j012
private theorem j014 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 4091 4852 88964 :=
  checkedWindow_join (start := 4091) (p := 2035) (q := 2817) (a := 44385) (b := 44579) j006 j013
private theorem j015 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 8943 877 11141 :=
  checkedWindow_join (start := 8943) (p := 433) (q := 444) (a := 5563) (b := 5578) (allCol176 rowsChecked) (allCol177 rowsChecked)
private theorem j016 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 9820 939 11182 :=
  checkedWindow_join (start := 9820) (p := 463) (q := 476) (a := 5586) (b := 5596) (allCol178 rowsChecked) (allCol179 rowsChecked)
private theorem j017 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 8943 1816 22323 :=
  checkedWindow_join (start := 8943) (p := 877) (q := 939) (a := 11141) (b := 11182) j015 j016
private theorem j018 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 10759 1014 11148 :=
  checkedWindow_join (start := 10759) (p := 500) (q := 514) (a := 5581) (b := 5567) (allCol180 rowsChecked) (allCol181 rowsChecked)
private theorem j019 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 11773 1081 11185 :=
  checkedWindow_join (start := 11773) (p := 522) (q := 559) (a := 5585) (b := 5600) (allCol182 rowsChecked) (allCol183 rowsChecked)
private theorem j020 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 10759 2095 22333 :=
  checkedWindow_join (start := 10759) (p := 1014) (q := 1081) (a := 11148) (b := 11185) j018 j019
private theorem j021 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 8943 3911 44656 :=
  checkedWindow_join (start := 8943) (p := 1816) (q := 2095) (a := 22323) (b := 22333) j017 j020
private theorem j022 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 12854 1196 11187 :=
  checkedWindow_join (start := 12854) (p := 590) (q := 606) (a := 5591) (b := 5596) (allCol184 rowsChecked) (allCol185 rowsChecked)
private theorem j023 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 14050 1289 11177 :=
  checkedWindow_join (start := 14050) (p := 645) (q := 644) (a := 5602) (b := 5575) (allCol186 rowsChecked) (allCol187 rowsChecked)
private theorem j024 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 12854 2485 22364 :=
  checkedWindow_join (start := 12854) (p := 1196) (q := 1289) (a := 11187) (b := 11177) j022 j023
private theorem j025 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 15339 1417 11201 :=
  checkedWindow_join (start := 15339) (p := 695) (q := 722) (a := 5597) (b := 5604) (allCol188 rowsChecked) (allCol189 rowsChecked)
private theorem j026 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 16756 1528 11208 :=
  checkedWindow_join (start := 16756) (p := 738) (q := 790) (a := 5609) (b := 5599) (allCol190 rowsChecked) (allCol191 rowsChecked)
private theorem j027 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 15339 2945 22409 :=
  checkedWindow_join (start := 15339) (p := 1417) (q := 1528) (a := 11201) (b := 11208) j025 j026
private theorem j028 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 12854 5430 44773 :=
  checkedWindow_join (start := 12854) (p := 2485) (q := 2945) (a := 22364) (b := 22409) j024 j027
private theorem j029 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 8943 9341 89429 :=
  checkedWindow_join (start := 8943) (p := 3911) (q := 5430) (a := 44656) (b := 44773) j021 j028
private theorem j030 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 4091 14193 178393 :=
  checkedWindow_join (start := 4091) (p := 4852) (q := 9341) (a := 88964) (b := 89429) j014 j029
theorem colWindow05 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 4091 14193 178393 := j030

end Elkies28.K28FourData
