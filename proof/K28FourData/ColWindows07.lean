import K28FourData.RowWindows
import K28FourData.Col224
import K28FourData.Col225
import K28FourData.Col226
import K28FourData.Col227
import K28FourData.Col228
import K28FourData.Col229
import K28FourData.Col230
import K28FourData.Col231
import K28FourData.Col232
import K28FourData.Col233
import K28FourData.Col234
import K28FourData.Col235
import K28FourData.Col236
import K28FourData.Col237
import K28FourData.Col238
import K28FourData.Col239
import K28FourData.Col240
import K28FourData.Col241
import K28FourData.Col242
import K28FourData.Col243
import K28FourData.Col244
import K28FourData.Col245

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 18000
set_option maxHeartbeats 0

private theorem j000 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 60519 3072 6845 :=
  checkedWindow_join (start := 60519) (p := 1536) (q := 1536) (a := 3492) (b := 3353) (allCol224 rowsChecked) (allCol225 rowsChecked)
private theorem j001 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 65127 3072 6269 :=
  checkedWindow_join (start := 65127) (p := 1536) (q := 1536) (a := 3117) (b := 3152) (allCol227 rowsChecked) (allCol228 rowsChecked)
private theorem j002 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 63591 4608 9582 :=
  checkedWindow_join (start := 63591) (p := 1536) (q := 3072) (a := 3313) (b := 6269) (allCol226 rowsChecked) j001
private theorem j003 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 60519 7680 16427 :=
  checkedWindow_join (start := 60519) (p := 3072) (q := 4608) (a := 6845) (b := 9582) j000 j002
private theorem j004 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 69735 3072 5975 :=
  checkedWindow_join (start := 69735) (p := 1536) (q := 1536) (a := 3108) (b := 2867) (allCol230 rowsChecked) (allCol231 rowsChecked)
private theorem j005 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 68199 4608 8932 :=
  checkedWindow_join (start := 68199) (p := 1536) (q := 3072) (a := 2957) (b := 5975) (allCol229 rowsChecked) j004
private theorem j006 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 74343 3072 5709 :=
  checkedWindow_join (start := 74343) (p := 1536) (q := 1536) (a := 2880) (b := 2829) (allCol233 rowsChecked) (allCol234 rowsChecked)
private theorem j007 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 72807 4608 8633 :=
  checkedWindow_join (start := 72807) (p := 1536) (q := 3072) (a := 2924) (b := 5709) (allCol232 rowsChecked) j006
private theorem j008 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 68199 9216 17565 :=
  checkedWindow_join (start := 68199) (p := 4608) (q := 4608) (a := 8932) (b := 8633) j005 j007
private theorem j009 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 60519 16896 33992 :=
  checkedWindow_join (start := 60519) (p := 7680) (q := 9216) (a := 16427) (b := 17565) j003 j008
private theorem j010 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 77415 3072 5509 :=
  checkedWindow_join (start := 77415) (p := 1536) (q := 1536) (a := 2757) (b := 2752) (allCol235 rowsChecked) (allCol236 rowsChecked)
private theorem j011 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 82023 3072 5245 :=
  checkedWindow_join (start := 82023) (p := 1536) (q := 1536) (a := 2675) (b := 2570) (allCol238 rowsChecked) (allCol239 rowsChecked)
private theorem j012 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 80487 4608 7849 :=
  checkedWindow_join (start := 80487) (p := 1536) (q := 3072) (a := 2604) (b := 5245) (allCol237 rowsChecked) j011
private theorem j013 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 77415 7680 13358 :=
  checkedWindow_join (start := 77415) (p := 3072) (q := 4608) (a := 5509) (b := 7849) j010 j012
private theorem j014 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 86631 3072 4833 :=
  checkedWindow_join (start := 86631) (p := 1536) (q := 1536) (a := 2441) (b := 2392) (allCol241 rowsChecked) (allCol242 rowsChecked)
private theorem j015 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 85095 4608 7296 :=
  checkedWindow_join (start := 85095) (p := 1536) (q := 3072) (a := 2463) (b := 4833) (allCol240 rowsChecked) j014
private theorem j016 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 91239 1706 2533 :=
  checkedWindow_join (start := 91239) (p := 1536) (q := 170) (a := 2246) (b := 287) (allCol244 rowsChecked) (allCol245 rowsChecked)
private theorem j017 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 89703 3242 4789 :=
  checkedWindow_join (start := 89703) (p := 1536) (q := 1706) (a := 2256) (b := 2533) (allCol243 rowsChecked) j016
private theorem j018 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 85095 7850 12085 :=
  checkedWindow_join (start := 85095) (p := 4608) (q := 3242) (a := 7296) (b := 4789) j015 j017
private theorem j019 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 77415 15530 25443 :=
  checkedWindow_join (start := 77415) (p := 7680) (q := 7850) (a := 13358) (b := 12085) j013 j018
private theorem j020 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 60519 32426 59435 :=
  checkedWindow_join (start := 60519) (p := 16896) (q := 15530) (a := 33992) (b := 25443) j009 j019
theorem colWindow07 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 60519 32426 59435 := j020

end Elkies28.K28FourData
