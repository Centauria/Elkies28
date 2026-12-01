import New.Congruences.BrumerStark.BurnsSequence

/-!
# The actual principal-divisor/ray-class interface for DKSW (9) -> (10)

This file uses the repository's definitions without redefining them:
`New.BrumerStark.smoothUnits`, `divMap`, `divisorsOff`, `divD`, and
`principalDivisors`.  Thus `DivisorRayClass` below is definitionally the type
abbreviated by `ERH.LiteratureInputs.DKRayClass` in
`New/LiteratureInputs/DasguptaKakdeLiteral.lean` (with `T = layerPlacesAbove`).

The new content is the exact kernel of the divisor-to-ray-class surjection,
with an actual smooth-unit generator, its T-congruences, and vanishing at T.
No minus-group-ring action or annihilation statement is assumed here.
-/

noncomputable section

open IsDedekindDomain NumberField
open New New.BrumerStark

namespace DKSW.RayClassObject

variable (H : Type*) [Field H] [NumberField H]
variable (T : Set (HeightOneSpectrum (𝓞 H)))

/-- The literal divisor quotient used by `DKRayClass`; this is not a placeholder. -/
abbrev DivisorRayClass := divisorsOff H T ⧸ principalDivisors H T

/-- The canonical map from divisors coprime to `T` to their ray classes. -/
noncomputable def divisorClass : divisorsOff H T →+ DivisorRayClass H T :=
  QuotientAddGroup.mk' (principalDivisors H T)

/-- Every actual ray class has a divisor representative coprime to `T`. -/
theorem divisorClass_surjective : Function.Surjective (divisorClass H T) :=
  QuotientAddGroup.mk'_surjective (principalDivisors H T)

/-- Exact kernel of the divisor-to-ray-class map. -/
theorem divisorClass_eq_zero_iff {d : divisorsOff H T} :
    divisorClass H T d = 0 ↔ d ∈ principalDivisors H T := by
  exact QuotientAddGroup.eq_zero_iff d

/-- A zero ray class has a generator which is a field unit satisfying every
`T`-congruence.  This is the principal-ideal/element-congruence filter in (10). -/
theorem divisorClass_eq_zero_iff_exists_smoothUnit {d : divisorsOff H T} :
    divisorClass H T d = 0 ↔
      ∃ α : Additive (smoothUnits H T), divD H T α = d := by
  rw [divisorClass_eq_zero_iff]
  exact Iff.rfl

/-- The generator supplied by a zero class, with all of the relevant source
predicates retained: the divisor equality, congruence at each `w ∈ T`, and
vanishing of the divisor coefficients at `T`. -/
theorem zero_class_smoothUnit_spec {d : divisorsOff H T}
    (hd : divisorClass H T d = 0) :
    ∃ α : Additive (smoothUnits H T), divD H T α = d ∧
      (∀ w ∈ T, w.valuation H
        ((((Additive.toMul α : smoothUnits H T) : Hˣ) : H) - 1) < 1) ∧
      (∀ w ∈ T, (d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w = 0) := by
  obtain ⟨α, hα⟩ := (divisorClass_eq_zero_iff_exists_smoothUnit H T).1 hd
  exact ⟨α, hα, (Additive.toMul α).property, d.property⟩

/-- Equality of actual ray classes is exactly principality of the difference. -/
theorem divisorClass_eq_iff_sub_mem {d e : divisorsOff H T} :
    divisorClass H T d = divisorClass H T e ↔
      d - e ∈ principalDivisors H T := by
  rw [← sub_eq_zero, ← map_sub, divisorClass_eq_zero_iff]

/-- Equality of ray classes supplies a smooth-unit generator for the difference. -/
theorem divisorClass_eq_iff_exists_smoothUnit {d e : divisorsOff H T} :
    divisorClass H T d = divisorClass H T e ↔
      ∃ α : Additive (smoothUnits H T), divD H T α = d - e := by
  rw [divisorClass_eq_iff_sub_mem]
  exact Iff.rfl

/-- Positive control: every divisor with an explicitly supplied smooth-unit
generator has zero ray class. -/
theorem divisorClass_of_smoothUnit_eq_zero {d : divisorsOff H T}
    (α : Additive (smoothUnits H T)) (hα : divD H T α = d) :
    divisorClass H T d = 0 :=
  (divisorClass_eq_zero_iff_exists_smoothUnit H T).2 ⟨α, hα⟩

/-- Negative control for the quotient test, not an arithmetic example: with no
principal relations, the nonzero divisor `1 : ℤ` is not identified with zero. -/
example : (QuotientAddGroup.mk (1 : ℤ) : ℤ ⧸ (⊥ : AddSubgroup ℤ)) ≠ 0 := by
  intro h
  have hm : (1 : ℤ) ∈ (⊥ : AddSubgroup ℤ) :=
    (QuotientAddGroup.eq_zero_iff (1 : ℤ)).1 h
  simp at hm

#print axioms DKSW.RayClassObject.divisorClass_surjective
#print axioms DKSW.RayClassObject.divisorClass_eq_zero_iff
#print axioms DKSW.RayClassObject.divisorClass_eq_zero_iff_exists_smoothUnit
#print axioms DKSW.RayClassObject.zero_class_smoothUnit_spec
#print axioms DKSW.RayClassObject.divisorClass_eq_iff_sub_mem
#print axioms DKSW.RayClassObject.divisorClass_eq_iff_exists_smoothUnit
#print axioms DKSW.RayClassObject.divisorClass_of_smoothUnit_eq_zero

end DKSW.RayClassObject
