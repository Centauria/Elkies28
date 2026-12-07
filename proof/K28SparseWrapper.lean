import SparseCSR
import K28RawAssembly

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000

/-!
# Sparse decoded-row assembly for the ordinary relations

A decoded CSR row has unique column indices.  Its full class sum is therefore
exactly the sum of its finitely many signed entries.  If that sparse sum is zero
(as supplied by an ideal factorization), the literal retained row is immediately
in the kernel of the actual ordinary presentation.  No prime-family injectivity
or blanket kernel hypothesis is needed.
-/

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.PackedCSR

namespace Elkies28.K28SparseRowAssembly

noncomputable section

open Elkies28.K28OrdinaryPresentation
open Elkies28.K28RetainedColumns
open Elkies28.K28RawAssembly

/-- The ordinary-class term carried by one packed signed CSR entry. -/
noncomputable def rawEntryTerm (e : Entry) : Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  SparseCSR.entryTerm rawClass e

/-- The full raw class sum of a sparse decoded row is its list sum, by the
checked generic sparse-CSR theorem. -/
theorem raw_sum_lookup (es : List Entry) (hu : UniqueCols es)
    (hb : ∀ e ∈ es, e.1 < 92945) :
    ∑ c, lookup es c.val • rawClass c = (es.map rawEntryTerm).sum := by
  exact SparseCSR.sum_lookup rawClass es hu hb

#print sig Elkies28.K28SparseRowAssembly.rawEntryTerm
#print sig Elkies28.K28SparseRowAssembly.raw_sum_lookup
#print axioms Elkies28.K28SparseRowAssembly.raw_sum_lookup

end
end Elkies28.K28SparseRowAssembly
