import K28SelectedRowLattice

namespace K28PublicSuffixProbe

public def selectedRowsProbe (i : Fin 16) : Fin 149155 := ⟨i.val, by omega⟩
public abbrev selectedLiteralProbe : Fin 16 → Fin 149155 := selectedRowsProbe

public theorem selectedLiteralProbe_strictMono : StrictMono selectedLiteralProbe := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  show selectedRowsProbe i.castSucc < selectedRowsProbe i.succ
  change i.castSucc.val < i.succ.val
  change i.val < i.val + 1
  omega

public theorem selectedLiteralProbe_injective : Function.Injective selectedLiteralProbe :=
  selectedLiteralProbe_strictMono.injective

public def selectedValues : List Nat := List.ofFn (fun i : Fin 16 => i.val)
public theorem selectedValues_length : selectedValues.length = 16 := List.length_ofFn
public theorem selectedLiteralProbe_apply (i : Fin 16) :
    (selectedLiteralProbe i : Nat) = i.val := rfl

public theorem selectedLiteralProbe_getElem (i : Nat) (hi : i < selectedValues.length) :
    selectedValues[i] = selectedLiteralProbe ⟨i, by rw [← selectedValues_length]; exact hi⟩ := by
  exact List.getElem_ofFn hi

end K28PublicSuffixProbe
