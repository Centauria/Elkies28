import K28RawDataLookupCore

namespace Elkies28.K28RawPrimeLookup

noncomputable section

open Elkies28.K28OrdinaryPresentation
open Elkies28.K28Column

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

#print sig Elkies28.K28RawPrimeLookup.column_eq_rawData_getElem_of_mem
#print axioms Elkies28.K28RawPrimeLookup.column_eq_rawData_getElem_of_mem

end
end Elkies28.K28RawPrimeLookup
