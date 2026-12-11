import K28FourData.ColWindows00
import K28FourData.ColWindows01
import K28FourData.ColWindows02
import K28FourData.ColWindows03
import K28FourData.ColWindows04
import K28FourData.ColWindows05
import K28FourData.ColWindows06
import K28FourData.ColWindows07

namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 18000
set_option maxHeartbeats 0

private theorem j000 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 0 64 692617 :=
  checkedWindow_join (start := 0) (p := 32) (q := 32) (a := 648493) (b := 44124) colWindow00 colWindow01
private theorem j001 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 64 561 163422 :=
  checkedWindow_join (start := 64) (p := 32) (q := 529) (a := 26461) (b := 136961) colWindow02 colWindow03
private theorem j002 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 0 625 856039 :=
  checkedWindow_join (start := 0) (p := 64) (q := 561) (a := 692617) (b := 163422) j000 j001
private theorem j003 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 625 17659 350629 :=
  checkedWindow_join (start := 625) (p := 3466) (q := 14193) (a := 172236) (b := 178393) colWindow04 colWindow05
private theorem j004 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 18284 74661 220071 :=
  checkedWindow_join (start := 18284) (p := 42235) (q := 32426) (a := 160636) (b := 59435) colWindow06 colWindow07
private theorem j005 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 625 92320 570700 :=
  checkedWindow_join (start := 625) (p := 17659) (q := 74661) (a := 350629) (b := 220071) j003 j004
private theorem j006 : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 0 92945 1426739 :=
  checkedWindow_join (start := 0) (p := 625) (q := 92320) (a := 856039) (b := 570700) j002 j005
theorem allCols : CheckedWindow (columnOK weights column wanted) (fun j => (column j).length) 0 92945 1426739 := j006

theorem literal_product : ((literalWeights weights).map (Int.castRingHom (ZMod 4))) *
      (FullData.A.map (Int.castRingHom (ZMod 4))) =
    (fun t j => lane (wanted (FullData.keep j).val) t.val : Matrix (Fin 20) (Fin 92638) (ZMod 4)) :=
  packed_literal_modFour rowsChecked allCols.1 (allCols.2.trans allRows.2.symm)

#print sig literal_product
#print axioms literal_product
assert_axioms_only literal_product

end Elkies28.K28FourData
