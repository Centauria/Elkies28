import K28AB1Final
import K28OrdinarySemanticCompat
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB3: exact mod-two relation kernel from the actual rows

Assume only that every one of the 149,155 literal signed rows of `FullData.A`
is an integral ordinary relation.  The mod-two row space is contained in the
kernel of the real ordinary mod-two presentation by row semantics.  The
literal mod-two matrix has rank at least 92,618, and AB1 identifies the range
of the real mod-two presentation as twenty-dimensional.  Rank-nullity then
forces the mod-two kernel to have dimension 92,618 as well, so the inclusion
is an equality.

No integral generation hypothesis, integral kernel exactness, class-number
value, global index, GRH/ERH hypothesis, or hidden-dimension vanishing is used.
-/

namespace Elkies28.K28AB3ModTwoExact

open K28OrdinarySemanticCompat

noncomputable section

/-- All literal rows reduce into the kernel of the real ordinary mod-two map. -/
theorem fullDataModTwoRelations_le_ker_of_raw_relations
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    fullDataModTwoRelations ≤
      LinearMap.ker (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) := by
  have hrows' : ∀ i, ordinaryPi K28OrdinaryPresentation.ordinaryPrime
      (FullData.A i) = 0 := by
    intro i
    rw [produced_ordinaryPi_eq_rankBridgePi]
    exact hrows i
  rw [fullDataModTwoRelations, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ordinaryPiModTwo_eq_zero_of_mem_integral_ker
    K28OrdinaryPresentation.ordinaryPrime (hrows' i)

/-- The retained ordinary mod-two range has dimension exactly twenty.  This is
the AB1 theorem restated in the AB3 namespace for downstream convenience. -/
theorem ordinary_modTwo_range_finrank_eq_twenty_of_raw_relations
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Module.finrank (ZMod 2) (LinearMap.range (ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime)) = 20 :=
  K28AB1Final.ordinary_range_finrank_eq_twenty_of_raw_relations hrows

/-- Rank-nullity and AB1 force the real ordinary mod-two kernel to have the
literal retained-row dimension 92,618. -/
theorem ordinary_modTwo_kernel_finrank_eq_92618_of_raw_relations
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Module.finrank (ZMod 2)
      (LinearMap.ker (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) = 92618 := by
  have hdecomp := LinearMap.finrank_range_add_finrank_ker
    (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdecomp
  have hr := ordinary_modTwo_range_finrank_eq_twenty_of_raw_relations hrows
  omega

/-- The literal mod-two row space has dimension at least 92,618. -/
theorem fullDataModTwoRelations_finrank_ge_92618 :
    92618 ≤ Module.finrank (ZMod 2) fullDataModTwoRelations := by
  rw [fullDataModTwoRelations_eq_matrix_rowSpan, ← Matrix.rank_eq_finrank_span_row]
  exact Elkies28.FinalProof.rank_ge_92618

/-- **Exact real ordinary mod-two relation kernel.**  The literal mod-two row
space is exactly the kernel of the real ordinary mod-two presentation map. -/
theorem fullDataModTwoRelations_eq_ker_of_raw_relations
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    fullDataModTwoRelations =
      LinearMap.ker (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) := by
  have hle := fullDataModTwoRelations_le_ker_of_raw_relations hrows
  have hlower := fullDataModTwoRelations_finrank_ge_92618
  have hker := ordinary_modTwo_kernel_finrank_eq_92618_of_raw_relations hrows
  have hmono : Module.finrank (ZMod 2) fullDataModTwoRelations ≤
      Module.finrank (ZMod 2)
        (LinearMap.ker (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :=
    Submodule.finrank_mono hle
  apply Submodule.eq_of_le_of_finrank_eq hle
  omega

/-- The literal mod-two quotient is linearly equivalent to the real ordinary
mod-two range.  This is the quotient form of the exact kernel theorem. -/
noncomputable def modTwoQuotientEquivRange_of_raw_relations
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    ((Fin 92638 → ZMod 2) ⧸ fullDataModTwoRelations) ≃ₗ[ZMod 2]
      LinearMap.range (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) :=
  (Submodule.quotEquivOfEq fullDataModTwoRelations
    (LinearMap.ker (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime))
    (fullDataModTwoRelations_eq_ker_of_raw_relations hrows)).trans
    (LinearMap.quotKerEquivRange
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime))

end

#print sig fullDataModTwoRelations_le_ker_of_raw_relations
#print sig ordinary_modTwo_range_finrank_eq_twenty_of_raw_relations
#print sig ordinary_modTwo_kernel_finrank_eq_92618_of_raw_relations
#print sig fullDataModTwoRelations_finrank_ge_92618
#print sig fullDataModTwoRelations_eq_ker_of_raw_relations
#print sig modTwoQuotientEquivRange_of_raw_relations
#print axioms fullDataModTwoRelations_le_ker_of_raw_relations
#print axioms ordinary_modTwo_range_finrank_eq_twenty_of_raw_relations
#print axioms ordinary_modTwo_kernel_finrank_eq_92618_of_raw_relations
#print axioms fullDataModTwoRelations_finrank_ge_92618
#print axioms fullDataModTwoRelations_eq_ker_of_raw_relations
#print axioms modTwoQuotientEquivRange_of_raw_relations
assert_axioms_only fullDataModTwoRelations_le_ker_of_raw_relations
  ordinary_modTwo_range_finrank_eq_twenty_of_raw_relations
  ordinary_modTwo_kernel_finrank_eq_92618_of_raw_relations
  fullDataModTwoRelations_finrank_ge_92618
  fullDataModTwoRelations_eq_ker_of_raw_relations
  modTwoQuotientEquivRange_of_raw_relations

end Elkies28.K28AB3ModTwoExact
