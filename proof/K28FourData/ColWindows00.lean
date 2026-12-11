import K28FourData.RowWindows
import K28FourData.Col000
import K28FourData.Direct001
import K28FourData.Col002
import K28FourData.Col003
import K28FourData.Col004
import K28FourData.Col005
import K28FourData.Direct006
import K28FourData.Col007
import K28FourData.Direct008
import K28FourData.Direct009
import K28FourData.Direct010
import K28FourData.Col011
import K28FourData.Direct012
import K28FourData.Direct013
import K28FourData.Col014
import K28FourData.Col015
import K28FourData.Col016
import K28FourData.Col017
import K28FourData.Col018
import K28FourData.Col019
import K28FourData.Col020
import K28FourData.Col021
import K28FourData.Col022
import K28FourData.Col023
import K28FourData.Col024
import K28FourData.Col025
import K28FourData.Col026
import K28FourData.Col027
import K28FourData.Col028
import K28FourData.Col029
import K28FourData.Col030
import K28FourData.Col031

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 18000
set_option maxHeartbeats 0

private theorem j000 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 0 2 90991 :=
  checkedWindow_join (start := 0) (p := 1) (q := 1) (a := 24622) (b := 66369) (allCol000 rowsChecked) (allCol001 rowsChecked)
private theorem j001 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 2 2 39437 :=
  checkedWindow_join (start := 2) (p := 1) (q := 1) (a := 19671) (b := 19766) (allCol002 rowsChecked) (allCol003 rowsChecked)
private theorem j002 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 0 4 130428 :=
  checkedWindow_join (start := 0) (p := 2) (q := 2) (a := 90991) (b := 39437) j000 j001
private theorem j003 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 4 2 34272 :=
  checkedWindow_join (start := 4) (p := 1) (q := 1) (a := 19673) (b := 14599) (allCol004 rowsChecked) (allCol005 rowsChecked)
private theorem j004 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 6 2 80814 :=
  checkedWindow_join (start := 6) (p := 1) (q := 1) (a := 66369) (b := 14445) (allCol006 rowsChecked) (allCol007 rowsChecked)
private theorem j005 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 4 4 115086 :=
  checkedWindow_join (start := 4) (p := 2) (q := 2) (a := 34272) (b := 80814) j003 j004
private theorem j006 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 0 8 245514 :=
  checkedWindow_join (start := 0) (p := 4) (q := 4) (a := 130428) (b := 115086) j002 j005
private theorem j007 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 8 2 132736 :=
  checkedWindow_join (start := 8) (p := 1) (q := 1) (a := 66368) (b := 66368) (allCol008 rowsChecked) (allCol009 rowsChecked)
private theorem j008 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 10 2 73986 :=
  checkedWindow_join (start := 10) (p := 1) (q := 1) (a := 66368) (b := 7618) (allCol010 rowsChecked) (allCol011 rowsChecked)
private theorem j009 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 8 4 206722 :=
  checkedWindow_join (start := 8) (p := 2) (q := 2) (a := 132736) (b := 73986) j007 j008
private theorem j010 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 12 2 132736 :=
  checkedWindow_join (start := 12) (p := 1) (q := 1) (a := 66368) (b := 66368) (allCol012 rowsChecked) (allCol013 rowsChecked)
private theorem j011 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 14 2 12276 :=
  checkedWindow_join (start := 14) (p := 1) (q := 1) (a := 6873) (b := 5403) (allCol014 rowsChecked) (allCol015 rowsChecked)
private theorem j012 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 12 4 145012 :=
  checkedWindow_join (start := 12) (p := 2) (q := 2) (a := 132736) (b := 12276) j010 j011
private theorem j013 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 8 8 351734 :=
  checkedWindow_join (start := 8) (p := 4) (q := 4) (a := 206722) (b := 145012) j009 j012
private theorem j014 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 0 16 597248 :=
  checkedWindow_join (start := 0) (p := 8) (q := 8) (a := 245514) (b := 351734) j006 j013
private theorem j015 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 16 2 9098 :=
  checkedWindow_join (start := 16) (p := 1) (q := 1) (a := 5202) (b := 3896) (allCol016 rowsChecked) (allCol017 rowsChecked)
private theorem j016 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 18 2 7907 :=
  checkedWindow_join (start := 18) (p := 1) (q := 1) (a := 3969) (b := 3938) (allCol018 rowsChecked) (allCol019 rowsChecked)
private theorem j017 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 16 4 17005 :=
  checkedWindow_join (start := 16) (p := 2) (q := 2) (a := 9098) (b := 7907) j015 j016
private theorem j018 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 20 2 8041 :=
  checkedWindow_join (start := 20) (p := 1) (q := 1) (a := 4143) (b := 3898) (allCol020 rowsChecked) (allCol021 rowsChecked)
private theorem j019 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 22 2 6073 :=
  checkedWindow_join (start := 22) (p := 1) (q := 1) (a := 3067) (b := 3006) (allCol022 rowsChecked) (allCol023 rowsChecked)
private theorem j020 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 20 4 14114 :=
  checkedWindow_join (start := 20) (p := 2) (q := 2) (a := 8041) (b := 6073) j018 j019
private theorem j021 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 16 8 31119 :=
  checkedWindow_join (start := 16) (p := 4) (q := 4) (a := 17005) (b := 14114) j017 j020
private theorem j022 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 24 2 5995 :=
  checkedWindow_join (start := 24) (p := 1) (q := 1) (a := 3093) (b := 2902) (allCol024 rowsChecked) (allCol025 rowsChecked)
private theorem j023 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 26 2 5409 :=
  checkedWindow_join (start := 26) (p := 1) (q := 1) (a := 2880) (b := 2529) (allCol026 rowsChecked) (allCol027 rowsChecked)
private theorem j024 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 24 4 11404 :=
  checkedWindow_join (start := 24) (p := 2) (q := 2) (a := 5995) (b := 5409) j022 j023
private theorem j025 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 28 2 4577 :=
  checkedWindow_join (start := 28) (p := 1) (q := 1) (a := 2432) (b := 2145) (allCol028 rowsChecked) (allCol029 rowsChecked)
private theorem j026 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 30 2 4145 :=
  checkedWindow_join (start := 30) (p := 1) (q := 1) (a := 2097) (b := 2048) (allCol030 rowsChecked) (allCol031 rowsChecked)
private theorem j027 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 28 4 8722 :=
  checkedWindow_join (start := 28) (p := 2) (q := 2) (a := 4577) (b := 4145) j025 j026
private theorem j028 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 24 8 20126 :=
  checkedWindow_join (start := 24) (p := 4) (q := 4) (a := 11404) (b := 8722) j024 j027
private theorem j029 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 16 16 51245 :=
  checkedWindow_join (start := 16) (p := 8) (q := 8) (a := 31119) (b := 20126) j021 j028
private theorem j030 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 0 32 648493 :=
  checkedWindow_join (start := 0) (p := 16) (q := 16) (a := 597248) (b := 51245) j014 j029
theorem colWindow00 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 0 32 648493 := j030

end Elkies28.K28FourData
