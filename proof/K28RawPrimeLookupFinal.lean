import K28RawDataLookupMember

set_option maxRecDepth 100000
set_option maxHeartbeats 200000

namespace Elkies28.K28RawPrimeLookup

noncomputable section

open Elkies28.K28OrdinaryPresentation
open Elkies28.K28Column

/-- A raw prime can be identified from a membership certificate and its raw
label, without reducing the full raw list. -/
theorem rawPrime_of_mem {c : Column} (hc : c ∈ rawData)
    (i : Fin 92945) (hi : c.rawColumn = i.val) : rawPrime i = c.prime := by
  have hi' : i.val < rawData.length := by
    rw [rawData_length]
    exact i.isLt
  have heq := column_eq_rawData_getElem_of_mem hc hi' hi
  exact congrArg Column.prime heq.symm

#print sig Elkies28.K28RawPrimeLookup.rawPrime_of_mem
#print axioms Elkies28.K28RawPrimeLookup.rawPrime_of_mem

end
end Elkies28.K28RawPrimeLookup
