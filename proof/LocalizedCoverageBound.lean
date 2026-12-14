import LocalizedEvaluationBoundCore
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Algebra.Field.ZMod
import K28Audit.AxiomCheck

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-!
# Linear algebra behind a finite square-class cover

A finite candidate space does not bound an invisible kernel merely because
its detecting rows are numerous.  The genuine coverage condition is inclusion
of that kernel in the kernel of the detecting linear map.  These elementary
lemmas record the resulting dimension inequality, without asserting that any
arithmetic cover or retained-generation statement has been proved.
-/

namespace Elkies28.LocalizedCoverageBound

open scoped BigOperators

variable {U V T : Type*}
variable [AddCommGroup U] [Module (ZMod 2) U] [Module.Finite (ZMod 2) U]
variable [AddCommGroup V] [Module (ZMod 2) V]
variable [AddCommGroup T] [Module (ZMod 2) T]

/-- A genuine coverage inclusion gives monotonicity of the invisible dimension. -/
theorem finrank_ker_le_finrank_ker_of_ker_le
    (f : U →ₗ[ZMod 2] V) (detector : U →ₗ[ZMod 2] T)
    (hcover : LinearMap.ker f ≤ LinearMap.ker detector) :
    Module.finrank (ZMod 2) (LinearMap.ker f) ≤
      Module.finrank (ZMod 2) (LinearMap.ker detector) :=
  Submodule.finrank_mono hcover

/-- The invisible dimension plus detector rank is at most the candidate-space dimension. -/
theorem finrank_ker_add_range_le
    (f : U →ₗ[ZMod 2] V) (detector : U →ₗ[ZMod 2] T)
    (hcover : LinearMap.ker f ≤ LinearMap.ker detector) :
    Module.finrank (ZMod 2) (LinearMap.ker f) +
        Module.finrank (ZMod 2) (LinearMap.range detector) ≤
      Module.finrank (ZMod 2) U := by
  calc
    Module.finrank (ZMod 2) (LinearMap.ker f) +
        Module.finrank (ZMod 2) (LinearMap.range detector)
      ≤ Module.finrank (ZMod 2) (LinearMap.ker detector) +
          Module.finrank (ZMod 2) (LinearMap.range detector) :=
        Nat.add_le_add_right (finrank_ker_le_finrank_ker_of_ker_le f detector hcover) _
    _ = Module.finrank (ZMod 2) (LinearMap.range detector) +
          Module.finrank (ZMod 2) (LinearMap.ker detector) :=
        Nat.add_comm _ _
    _ = Module.finrank (ZMod 2) U :=
        LinearMap.finrank_range_add_finrank_ker detector

/-- In basis notation, a candidate space of dimension `w` and detecting rank `ρ`
leave at most `w - ρ` invisible dimensions, provided the coverage hypothesis holds. -/
theorem finrank_ker_le_sub_range
    (f : U →ₗ[ZMod 2] V) (detector : U →ₗ[ZMod 2] T)
    (hcover : LinearMap.ker f ≤ LinearMap.ker detector) :
    Module.finrank (ZMod 2) (LinearMap.ker f) ≤
      Module.finrank (ZMod 2) U -
        Module.finrank (ZMod 2) (LinearMap.range detector) := by
  have hbound := finrank_ker_add_range_le f detector hcover
  omega

#print sig Elkies28.LocalizedCoverageBound.finrank_ker_le_finrank_ker_of_ker_le
#print sig Elkies28.LocalizedCoverageBound.finrank_ker_add_range_le
#print sig Elkies28.LocalizedCoverageBound.finrank_ker_le_sub_range

assert_axioms_only Elkies28.LocalizedCoverageBound.finrank_ker_le_finrank_ker_of_ker_le
assert_axioms_only Elkies28.LocalizedCoverageBound.finrank_ker_add_range_le
assert_axioms_only Elkies28.LocalizedCoverageBound.finrank_ker_le_sub_range

end Elkies28.LocalizedCoverageBound
