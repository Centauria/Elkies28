import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-! # Actual Krylov indices for the first two localized-row pilots

The original matrix source-row index and a pivot-table index are different
objects.  These small arithmetic checks identify only source rows 0 and 1 at
the indicated pivot positions in `K28CertifiedRowKernel.certifiedRow`.  They
do not assert that selected rows form a prefix, nor supply any row relation or
ordinary modulo-square generation.
-/

open Elkies28

namespace Elkies28.K28PilotIndices

open Elkies28.K28TwoLocal Elkies28.K28CertifiedRowKernel

/-- Pivot position 11730 is the original source row zero. -/
theorem certifiedRow_11730 : certifiedRow (11730 : Fin 92618) = (0 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.pivotRow 11730 = 0
  decide +kernel

/-- Pivot position 57766 is the original source row one, including the actual
raw/retained offset elsewhere in its sparse arithmetic certificate. -/
theorem certifiedRow_57766 : certifiedRow (57766 : Fin 92618) = (1 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.pivotRow 57766 = 1
  decide +kernel

/-- The first pilot belongs to the non-scalar source-row range. -/
theorem sourceRow_11730_nonScalar :
    (certifiedRow (11730 : Fin 92618)).val < 133640 := by
  rw [certifiedRow_11730]
  decide +kernel

/-- The second pilot belongs to the non-scalar source-row range. -/
theorem sourceRow_57766_nonScalar :
    (certifiedRow (57766 : Fin 92618)).val < 133640 := by
  rw [certifiedRow_57766]
  decide +kernel

/-- The two positions use different original rows, rather than identifying a
pivot index with a matrix source index. -/
theorem sourceRow_pilots_distinct :
    certifiedRow (11730 : Fin 92618) ≠ certifiedRow (57766 : Fin 92618) := by
  rw [certifiedRow_11730, certifiedRow_57766]
  intro h
  have hv : (0 : Fin 149155).val = (1 : Fin 149155).val := congrArg Fin.val h
  norm_num at hv

#print sig certifiedRow_11730
#print sig certifiedRow_57766
#print sig sourceRow_11730_nonScalar
#print sig sourceRow_57766_nonScalar
#print sig sourceRow_pilots_distinct

assert_axioms_only certifiedRow_11730
assert_axioms_only certifiedRow_57766
assert_axioms_only sourceRow_11730_nonScalar
assert_axioms_only sourceRow_57766_nonScalar
assert_axioms_only sourceRow_pilots_distinct

end Elkies28.K28PilotIndices
