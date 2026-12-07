import K28FinalDimTwo
import K28LargeRamifiedUpperBound
import K28Audit.Core

/-!
# Audit: the two real functionals certify `dim W ≥ 2`, hence `dim W = 2`

This file contains the *independence* half of the argument, separated from the
upper bound.

* `pairFunctional` is the pair `(χ110, χ101)` of the two genuine localized class
  characters, restricted to the real span `W` of the three large ramified
  classes.
* The proved concrete evaluations show that the two real classes `1` (i.e. `P1`)
  and `2` (i.e. `P2`) map to the standard basis `(0,1)` and `(1,0)`.  Hence
  `pairFunctional` is surjective and `dim W ≥ dim (F₂ × F₂) = 2`.
* Combined with the already proved `dim W ≤ 2` (derivative factorisation of the
  normalised integers, not an input of this file) this gives the strict
  equality `dim W = 2`.

No hypothesis about the value of the dimension, about class-group generation,
or about an exact presentation is used: the two functionals are constructed in
`K28ActualFunctionals` from the actual Kummer units, and their values on the
actual classes are proved in `K28FinalDimTwo`.
-/

open scoped NumberField BigOperators Pointwise
open NumberField IsDedekindDomain

namespace K28Audit
namespace Independence

noncomputable section

open Elkies28
open Elkies28.K28Final Elkies28.LargeRamifiedFactorCover Elkies28.LargeRamifiedDimTwo

/-- The pair of the two real localized class characters, restricted to `W`. -/
def pairFunctional : largeRamifiedW →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
  (chi110_actualFunctional.comp largeRamifiedW.subtype).prod
    (chi101_actualFunctional.comp largeRamifiedW.subtype)

/-- The real class of `P1` as an element of `W`. -/
def wOne : largeRamifiedW :=
  ⟨largeRamifiedClass 1, Submodule.subset_span (Set.mem_range_self 1)⟩

/-- The real class of `P2` as an element of `W`. -/
def wTwo : largeRamifiedW :=
  ⟨largeRamifiedClass 2, Submodule.subset_span (Set.mem_range_self 2)⟩

theorem wOne_coe : ((wOne : largeRamifiedW) : ModTwoClassGroup) = largeRamifiedClass 1 := rfl

theorem wTwo_coe : ((wTwo : largeRamifiedW) : ModTwoClassGroup) = largeRamifiedClass 2 := rfl

/-- The pair map read off on an element of `W`. -/
theorem pairFunctional_apply (x : largeRamifiedW) :
    pairFunctional x = (chi110_actualFunctional (x : ModTwoClassGroup),
      chi101_actualFunctional (x : ModTwoClassGroup)) := rfl

/-- `χ110` is zero on `P1`. -/
theorem chi110_classOne : chi110_actualFunctional (largeRamifiedClass 1) = 0 := by
  rw [chi110_actual_eval]
  decide

/-- `χ101` is one on `P1`. -/
theorem chi101_classOne : chi101_actualFunctional (largeRamifiedClass 1) = 1 := by
  rw [chi101_actual_eval]
  decide

/-- `χ110` is one on `P2`. -/
theorem chi110_classTwo : chi110_actualFunctional (largeRamifiedClass 2) = 1 := by
  rw [chi110_actual_eval]
  decide

/-- `χ101` is zero on `P2`. -/
theorem chi101_classTwo : chi101_actualFunctional (largeRamifiedClass 2) = 0 := by
  rw [chi101_actual_eval]
  decide

/-- The two functionals send `P1` to the first standard basis vector. -/
theorem pair_wOne : pairFunctional wOne = (0, 1) := by
  rw [pairFunctional_apply]
  show (chi110_actualFunctional (largeRamifiedClass 1),
    chi101_actualFunctional (largeRamifiedClass 1)) = (0, 1)
  rw [chi110_classOne, chi101_classOne]

/-- The two functionals send `P2` to the second standard basis vector. -/
theorem pair_wTwo : pairFunctional wTwo = (1, 0) := by
  rw [pairFunctional_apply]
  show (chi110_actualFunctional (largeRamifiedClass 2),
    chi101_actualFunctional (largeRamifiedClass 2)) = (1, 0)
  rw [chi110_classTwo, chi101_classTwo]

set_option maxHeartbeats 1000000 in
/-- Every pattern is realised by a real class combination in `W`. -/
theorem pairFunctional_combination (p : ZMod 2 × ZMod 2) :
    pairFunctional (p.1 • wTwo + p.2 • wOne) = p := by
  have hlin : pairFunctional (p.1 • wTwo + p.2 • wOne)
      = p.1 • pairFunctional wTwo + p.2 • pairFunctional wOne := by
    simp
  rw [hlin, pair_wTwo, pair_wOne]
  ext <;> simp

/-- The pair of real class characters is surjective on `F₂²`: every pattern is
realised by a real class combination in `W`. -/
theorem pairFunctional_surjective : Function.Surjective pairFunctional := by
  intro p
  exact ⟨p.1 • wTwo + p.2 • wOne, pairFunctional_combination p⟩

set_option maxHeartbeats 1000000 in
/-- **Independence half**: the real span has dimension at least two. -/
theorem two_le_finrank : 2 ≤ Module.finrank (ZMod 2) largeRamifiedW := by
  haveI : Module.Finite (ZMod 2) largeRamifiedW := by
    have hfin : Module.Finite (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range largeRamifiedClass)) :=
      Module.Finite.span_of_finite (ZMod 2) (Set.finite_range largeRamifiedClass)
    exact hfin
  have h := LinearMap.finrank_le_finrank_of_surjective (R := ZMod 2)
    pairFunctional_surjective
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega

/-- **Strict equality**: `dim W = 2`, from the independence lower bound and the
already proved real upper bound; neither is assumed as data here. -/
theorem dimW_eq_two : Module.finrank (ZMod 2) largeRamifiedW = 2 :=
  le_antisymm Elkies28.LargeRamifiedUpperBound.finrank_largeRamifiedW_le_two
    two_le_finrank

#print sig pairFunctional
#print sig pairFunctional_combination
#print sig pairFunctional_surjective
#print sig two_le_finrank
#print sig dimW_eq_two
#print axioms pairFunctional_combination
#print axioms two_le_finrank
#print axioms dimW_eq_two

end
end Independence
end K28Audit
