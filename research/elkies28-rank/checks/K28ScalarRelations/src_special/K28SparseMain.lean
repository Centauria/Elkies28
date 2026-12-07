import K28SparseWrapper

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.PackedCSR

namespace Elkies28.K28SparseRowAssembly

noncomputable section

open Elkies28.K28OrdinaryPresentation
open Elkies28.K28RetainedColumns
open Elkies28.K28RawAssembly

/-- A zero sparse class sum for the complete literal decode yields the actual
retained ordinary relation. -/
theorem ordinaryPi_A_of_decoded_entry_sum (i : Fin 149155) (es : List Entry)
    (hdecode : decode 131072 32 (FullData.rowCode i.val) = es)
    (hu : UniqueCols es) (hb : ∀ e ∈ es, e.1 < 92945)
    (hrel : (es.map rawEntryTerm).sum = 0) :
    ordinaryPi (FullData.A.row i) = 0 := by
  rw [ordinaryPi_apply]
  calc
    ∑ j, FullData.A.row i j • ordinaryClass j =
        ∑ c, zeroExtend (FullData.A.row i) c • rawClass c :=
      (raw_sum_zeroExtend (FullData.A.row i)).symm
    _ = ∑ c, (Elkies28.PackedCSR.raw 131072 32 FullData.rowCode).row i c • rawClass c := by
      rw [rawRow_eq_zero_extend i]
    _ = ∑ c, lookup (decode 131072 32 (FullData.rowCode i.val)) c.val • rawClass c := rfl
    _ = (es.map rawEntryTerm).sum := by
      rw [hdecode]
      exact raw_sum_lookup es hu hb
    _ = 0 := hrel

#print sig Elkies28.K28SparseRowAssembly.ordinaryPi_A_of_decoded_entry_sum
#print axioms Elkies28.K28SparseRowAssembly.ordinaryPi_A_of_decoded_entry_sum

end
end Elkies28.K28SparseRowAssembly
