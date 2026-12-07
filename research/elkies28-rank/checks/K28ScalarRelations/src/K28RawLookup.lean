import K28OrdinaryPresentation

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-! Membership-based lookup in the actual raw column family. -/

namespace Elkies28.K28RawLookup

noncomputable section

open Elkies28.K28OrdinaryPresentation Elkies28.K28Column Elkies28.K28RootDatum

/-- The accepted raw-column range identifies the label at every lookup index. -/
theorem rawData_getElem_rawColumn {i : ℕ} (hi : i < rawData.length) :
    rawData[i].rawColumn = i := by
  have h := congrArg (fun l : List ℕ => l[i]?) rawData_rawColumns
  have hi' : i < 92945 := by
    rw [← rawData_length]
    exact hi
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_range hi', Option.map_some, Option.some.injEq] using h

/-- A member of the actual raw list is the entry at its own raw label. -/
theorem column_eq_rawData_getElem_of_mem {c : Column} (hc : c ∈ rawData)
    {i : ℕ} (hi : i < rawData.length) (hlabel : c.rawColumn = i) :
    c = rawData[i] := by
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hc
  have hji : j = i := by
    calc
      j = rawData[j].rawColumn := (rawData_getElem_rawColumn hj).symm
      _ = c.rawColumn := congrArg Column.rawColumn hget
      _ = i := hlabel
  subst j
  exact hget.symm

/-- Identify a raw prime from a membership certificate and its raw label. -/
theorem rawPrime_of_mem {c : Column} (hc : c ∈ rawData)
    (i : Fin 92945) (hi : c.rawColumn = i.val) : rawPrime i = c.prime := by
  have hi' : i.val < rawData.length := by
    rw [rawData_length]
    exact i.isLt
  have heq := column_eq_rawData_getElem_of_mem hc hi' hi
  exact congrArg Column.prime heq.symm

/-- Root-labelled version exposing the actual ordinary class directly. -/
theorem rawClass_ofDatum_of_mem (d : Datum) (hc : K28Column.ofDatum d ∈ rawData)
    (i : Fin 92945) (hi : d.rawColumn = i.val) :
    rawClass i = Additive.ofMul d.primeIdeal.classGroupMk := by
  change Additive.ofMul (rawPrime i).classGroupMk = _
  rw [rawPrime_of_mem hc i hi]
  simp only [ofDatum, Datum.primeIdeal]

end
end Elkies28.K28RawLookup

#print sig Elkies28.K28RawLookup.rawPrime_of_mem
#print sig Elkies28.K28RawLookup.rawClass_ofDatum_of_mem
#print axioms Elkies28.K28RawLookup.rawPrime_of_mem
#print axioms Elkies28.K28RawLookup.rawClass_ofDatum_of_mem
