import K28FourData.Row000
import K28FourData.Row001
import K28FourData.Row002
import K28FourData.Row003
import K28FourData.Row004
import K28FourData.Row005
import K28FourData.Row006
import K28FourData.Row007
import K28FourData.Row008
import K28FourData.Row009
import K28FourData.Row010
import K28FourData.Row011
import K28FourData.Row012
import K28FourData.Row013
import K28FourData.Row014
import K28FourData.Row015
import K28FourData.Row016
import K28FourData.Row017
import K28FourData.Row018
import K28FourData.Row019
import K28FourData.Row020
import K28FourData.Row021
import K28FourData.Row022
import K28FourData.Row023
import K28FourData.Row024
import K28FourData.Row025
import K28FourData.Row026
import K28FourData.Row027

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 18000
set_option maxHeartbeats 0

private theorem j000 : CheckedWindow (usedRowOK weights) (usedCount weights) 5376 10752 149021 :=
  checkedWindow_join (start := 5376) (p := 5376) (q := 5376) (a := 75444) (b := 73577) allRow001 allRow002
private theorem j001 : CheckedWindow (usedRowOK weights) (usedCount weights) 0 16128 229725 :=
  checkedWindow_join (start := 0) (p := 5376) (q := 10752) (a := 80704) (b := 149021) allRow000 j000
private theorem j002 : CheckedWindow (usedRowOK weights) (usedCount weights) 16128 10752 137413 :=
  checkedWindow_join (start := 16128) (p := 5376) (q := 5376) (a := 69393) (b := 68020) allRow003 allRow004
private theorem j003 : CheckedWindow (usedRowOK weights) (usedCount weights) 26880 10752 127768 :=
  checkedWindow_join (start := 26880) (p := 5376) (q := 5376) (a := 64637) (b := 63131) allRow005 allRow006
private theorem j004 : CheckedWindow (usedRowOK weights) (usedCount weights) 16128 21504 265181 :=
  checkedWindow_join (start := 16128) (p := 10752) (q := 10752) (a := 137413) (b := 127768) j002 j003
private theorem j005 : CheckedWindow (usedRowOK weights) (usedCount weights) 0 37632 494906 :=
  checkedWindow_join (start := 0) (p := 16128) (q := 21504) (a := 229725) (b := 265181) j001 j004
private theorem j006 : CheckedWindow (usedRowOK weights) (usedCount weights) 43008 10752 118148 :=
  checkedWindow_join (start := 43008) (p := 5376) (q := 5376) (a := 59525) (b := 58623) allRow008 allRow009
private theorem j007 : CheckedWindow (usedRowOK weights) (usedCount weights) 37632 16128 179550 :=
  checkedWindow_join (start := 37632) (p := 5376) (q := 10752) (a := 61402) (b := 118148) allRow007 j006
private theorem j008 : CheckedWindow (usedRowOK weights) (usedCount weights) 53760 10752 111146 :=
  checkedWindow_join (start := 53760) (p := 5376) (q := 5376) (a := 55870) (b := 55276) allRow010 allRow011
private theorem j009 : CheckedWindow (usedRowOK weights) (usedCount weights) 64512 10752 106168 :=
  checkedWindow_join (start := 64512) (p := 5376) (q := 5376) (a := 53063) (b := 53105) allRow012 allRow013
private theorem j010 : CheckedWindow (usedRowOK weights) (usedCount weights) 53760 21504 217314 :=
  checkedWindow_join (start := 53760) (p := 10752) (q := 10752) (a := 111146) (b := 106168) j008 j009
private theorem j011 : CheckedWindow (usedRowOK weights) (usedCount weights) 37632 37632 396864 :=
  checkedWindow_join (start := 37632) (p := 16128) (q := 21504) (a := 179550) (b := 217314) j007 j010
private theorem j012 : CheckedWindow (usedRowOK weights) (usedCount weights) 0 75264 891770 :=
  checkedWindow_join (start := 0) (p := 37632) (q := 37632) (a := 494906) (b := 396864) j005 j011
private theorem j013 : CheckedWindow (usedRowOK weights) (usedCount weights) 80640 10752 100600 :=
  checkedWindow_join (start := 80640) (p := 5376) (q := 5376) (a := 50753) (b := 49847) allRow015 allRow016
private theorem j014 : CheckedWindow (usedRowOK weights) (usedCount weights) 75264 16128 152826 :=
  checkedWindow_join (start := 75264) (p := 5376) (q := 10752) (a := 52226) (b := 100600) allRow014 j013
private theorem j015 : CheckedWindow (usedRowOK weights) (usedCount weights) 91392 10752 96391 :=
  checkedWindow_join (start := 91392) (p := 5376) (q := 5376) (a := 49225) (b := 47166) allRow017 allRow018
private theorem j016 : CheckedWindow (usedRowOK weights) (usedCount weights) 102144 10752 92440 :=
  checkedWindow_join (start := 102144) (p := 5376) (q := 5376) (a := 46249) (b := 46191) allRow019 allRow020
private theorem j017 : CheckedWindow (usedRowOK weights) (usedCount weights) 91392 21504 188831 :=
  checkedWindow_join (start := 91392) (p := 10752) (q := 10752) (a := 96391) (b := 92440) j015 j016
private theorem j018 : CheckedWindow (usedRowOK weights) (usedCount weights) 75264 37632 341657 :=
  checkedWindow_join (start := 75264) (p := 16128) (q := 21504) (a := 152826) (b := 188831) j014 j017
private theorem j019 : CheckedWindow (usedRowOK weights) (usedCount weights) 118272 10752 88486 :=
  checkedWindow_join (start := 118272) (p := 5376) (q := 5376) (a := 44968) (b := 43518) allRow022 allRow023
private theorem j020 : CheckedWindow (usedRowOK weights) (usedCount weights) 112896 16128 133721 :=
  checkedWindow_join (start := 112896) (p := 5376) (q := 10752) (a := 45235) (b := 88486) allRow021 j019
private theorem j021 : CheckedWindow (usedRowOK weights) (usedCount weights) 129024 10752 50369 :=
  checkedWindow_join (start := 129024) (p := 5376) (q := 5376) (a := 39198) (b := 11171) allRow024 allRow025
private theorem j022 : CheckedWindow (usedRowOK weights) (usedCount weights) 139776 9379 9222 :=
  checkedWindow_join (start := 139776) (p := 5376) (q := 4003) (a := 5913) (b := 3309) allRow026 allRow027
private theorem j023 : CheckedWindow (usedRowOK weights) (usedCount weights) 129024 20131 59591 :=
  checkedWindow_join (start := 129024) (p := 10752) (q := 9379) (a := 50369) (b := 9222) j021 j022
private theorem j024 : CheckedWindow (usedRowOK weights) (usedCount weights) 112896 36259 193312 :=
  checkedWindow_join (start := 112896) (p := 16128) (q := 20131) (a := 133721) (b := 59591) j020 j023
private theorem j025 : CheckedWindow (usedRowOK weights) (usedCount weights) 75264 73891 534969 :=
  checkedWindow_join (start := 75264) (p := 37632) (q := 36259) (a := 341657) (b := 193312) j018 j024
private theorem j026 : CheckedWindow (usedRowOK weights) (usedCount weights) 0 149155 1426739 :=
  checkedWindow_join (start := 0) (p := 75264) (q := 73891) (a := 891770) (b := 534969) j012 j025
theorem allRows : CheckedWindow (usedRowOK weights) (usedCount weights) 0 149155 1426739 := j026
theorem rowsChecked : RowsOK := allRows.1

end Elkies28.K28FourData
