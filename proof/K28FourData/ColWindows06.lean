import K28FourData.RowWindows
import K28FourData.Col192
import K28FourData.Col193
import K28FourData.Col194
import K28FourData.Col195
import K28FourData.Col196
import K28FourData.Col197
import K28FourData.Col198
import K28FourData.Col199
import K28FourData.Col200
import K28FourData.Col201
import K28FourData.Col202
import K28FourData.Col203
import K28FourData.Col204
import K28FourData.Col205
import K28FourData.Col206
import K28FourData.Col207
import K28FourData.Col208
import K28FourData.Col209
import K28FourData.Col210
import K28FourData.Col211
import K28FourData.Col212
import K28FourData.Col213
import K28FourData.Col214
import K28FourData.Col215
import K28FourData.Col216
import K28FourData.Col217
import K28FourData.Col218
import K28FourData.Col219
import K28FourData.Col220
import K28FourData.Col221
import K28FourData.Col222
import K28FourData.Col223

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 18000
set_option maxHeartbeats 0

private theorem j000 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 18284 1685 11213 :=
  checkedWindow_join (start := 18284) (p := 836) (q := 849) (a := 5610) (b := 5603) (allCol192 rowsChecked) (allCol193 rowsChecked)
private theorem j001 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 19969 1789 11222 :=
  checkedWindow_join (start := 19969) (p := 879) (q := 910) (a := 5616) (b := 5606) (allCol194 rowsChecked) (allCol195 rowsChecked)
private theorem j002 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 18284 3474 22435 :=
  checkedWindow_join (start := 18284) (p := 1685) (q := 1789) (a := 11213) (b := 11222) j000 j001
private theorem j003 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 21758 1941 11234 :=
  checkedWindow_join (start := 21758) (p := 974) (q := 967) (a := 5614) (b := 5620) (allCol196 rowsChecked) (allCol197 rowsChecked)
private theorem j004 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 23699 2079 11223 :=
  checkedWindow_join (start := 23699) (p := 1027) (q := 1052) (a := 5612) (b := 5611) (allCol198 rowsChecked) (allCol199 rowsChecked)
private theorem j005 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 21758 4020 22457 :=
  checkedWindow_join (start := 21758) (p := 1941) (q := 2079) (a := 11234) (b := 11223) j003 j004
private theorem j006 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 18284 7494 44892 :=
  checkedWindow_join (start := 18284) (p := 3474) (q := 4020) (a := 22435) (b := 22457) j002 j005
private theorem j007 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 25778 2284 11214 :=
  checkedWindow_join (start := 25778) (p := 1123) (q := 1161) (a := 5610) (b := 5604) (allCol200 rowsChecked) (allCol201 rowsChecked)
private theorem j008 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 28062 2439 11227 :=
  checkedWindow_join (start := 28062) (p := 1200) (q := 1239) (a := 5613) (b := 5614) (allCol202 rowsChecked) (allCol203 rowsChecked)
private theorem j009 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 25778 4723 22441 :=
  checkedWindow_join (start := 25778) (p := 2284) (q := 2439) (a := 11214) (b := 11227) j007 j008
private theorem j010 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 30501 2633 11225 :=
  checkedWindow_join (start := 30501) (p := 1324) (q := 1309) (a := 5612) (b := 5613) (allCol204 rowsChecked) (allCol205 rowsChecked)
private theorem j011 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 33134 2864 11191 :=
  checkedWindow_join (start := 33134) (p := 1412) (q := 1452) (a := 5620) (b := 5571) (allCol206 rowsChecked) (allCol207 rowsChecked)
private theorem j012 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 30501 5497 22416 :=
  checkedWindow_join (start := 30501) (p := 2633) (q := 2864) (a := 11225) (b := 11191) j010 j011
private theorem j013 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 25778 10220 44857 :=
  checkedWindow_join (start := 25778) (p := 4723) (q := 5497) (a := 22441) (b := 22416) j009 j012
private theorem j014 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 18284 17714 89749 :=
  checkedWindow_join (start := 18284) (p := 7494) (q := 10220) (a := 44892) (b := 44857) j006 j013
private theorem j015 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 35998 3017 10933 :=
  checkedWindow_join (start := 35998) (p := 1501) (q := 1516) (a := 5533) (b := 5400) (allCol208 rowsChecked) (allCol209 rowsChecked)
private theorem j016 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 39015 3072 10128 :=
  checkedWindow_join (start := 39015) (p := 1536) (q := 1536) (a := 5137) (b := 4991) (allCol210 rowsChecked) (allCol211 rowsChecked)
private theorem j017 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 35998 6089 21061 :=
  checkedWindow_join (start := 35998) (p := 3017) (q := 3072) (a := 10933) (b := 10128) j015 j016
private theorem j018 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 42087 3072 9622 :=
  checkedWindow_join (start := 42087) (p := 1536) (q := 1536) (a := 4879) (b := 4743) (allCol212 rowsChecked) (allCol213 rowsChecked)
private theorem j019 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 45159 3072 8952 :=
  checkedWindow_join (start := 45159) (p := 1536) (q := 1536) (a := 4504) (b := 4448) (allCol214 rowsChecked) (allCol215 rowsChecked)
private theorem j020 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 42087 6144 18574 :=
  checkedWindow_join (start := 42087) (p := 3072) (q := 3072) (a := 9622) (b := 8952) j018 j019
private theorem j021 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 35998 12233 39635 :=
  checkedWindow_join (start := 35998) (p := 6089) (q := 6144) (a := 21061) (b := 18574) j017 j020
private theorem j022 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 48231 3072 8322 :=
  checkedWindow_join (start := 48231) (p := 1536) (q := 1536) (a := 4200) (b := 4122) (allCol216 rowsChecked) (allCol217 rowsChecked)
private theorem j023 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 51303 3072 8048 :=
  checkedWindow_join (start := 51303) (p := 1536) (q := 1536) (a := 4056) (b := 3992) (allCol218 rowsChecked) (allCol219 rowsChecked)
private theorem j024 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 48231 6144 16370 :=
  checkedWindow_join (start := 48231) (p := 3072) (q := 3072) (a := 8322) (b := 8048) j022 j023
private theorem j025 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 54375 3072 7595 :=
  checkedWindow_join (start := 54375) (p := 1536) (q := 1536) (a := 3846) (b := 3749) (allCol220 rowsChecked) (allCol221 rowsChecked)
private theorem j026 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 57447 3072 7287 :=
  checkedWindow_join (start := 57447) (p := 1536) (q := 1536) (a := 3734) (b := 3553) (allCol222 rowsChecked) (allCol223 rowsChecked)
private theorem j027 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 54375 6144 14882 :=
  checkedWindow_join (start := 54375) (p := 3072) (q := 3072) (a := 7595) (b := 7287) j025 j026
private theorem j028 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 48231 12288 31252 :=
  checkedWindow_join (start := 48231) (p := 6144) (q := 6144) (a := 16370) (b := 14882) j024 j027
private theorem j029 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 35998 24521 70887 :=
  checkedWindow_join (start := 35998) (p := 12233) (q := 12288) (a := 39635) (b := 31252) j021 j028
private theorem j030 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 18284 42235 160636 :=
  checkedWindow_join (start := 18284) (p := 17714) (q := 24521) (a := 89749) (b := 70887) j014 j029
theorem colWindow06 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 18284 42235 160636 := j030

end Elkies28.K28FourData
