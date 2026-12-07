import CoreRamifiedAdapter

open Elkies28 IsDedekindDomain

namespace Elkies28.CoreExact

noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
variable {S₀ S : Set (HeightOneSpectrum R)}

/-- The proved multiplicative localization kernel, rewritten on `Additive` class groups. -/
theorem ker_integerExtension_toAdditive (h : S₀ ⊆ S) :
    (integerClassExtension K h).toAdditive.ker =
      AddSubgroup.closure ((fun v : HeightOneSpectrum R ↦ Additive.ofMul
        (ClassGroup.extendedHom R (S₀.integer K) v.classGroupMk)) '' (S \ S₀)) := by
  let Gm : Set (ClassGroup (S₀.integer K)) :=
    (fun v : HeightOneSpectrum R ↦
      ClassGroup.extendedHom R (S₀.integer K) v.classGroupMk) '' (S \ S₀)
  let Ga : Set (Additive (ClassGroup (S₀.integer K))) :=
    (fun v : HeightOneSpectrum R ↦ Additive.ofMul
      (ClassGroup.extendedHom R (S₀.integer K) v.classGroupMk)) '' (S \ S₀)
  change (integerClassExtension K h).toAdditive.ker = AddSubgroup.closure Ga
  have hG : Additive.toMul ⁻¹' Gm = Ga := by
    ext x
    constructor
    · rintro ⟨v, hv, hx⟩
      exact ⟨v, hv, congrArg Additive.ofMul hx⟩
    · rintro ⟨v, hv, hx⟩
      exact ⟨v, hv, congrArg Additive.toMul hx⟩
  rw [← hG]
  have hc := congrArg (fun H : Subgroup (ClassGroup (S₀.integer K)) ↦ H.toAddSubgroup)
    (ker_integer_extension_eq_diff K h)
  rw [Subgroup.toAddSubgroup_closure] at hc
  rw [← hc]
  ext x
  rfl

/-- Exact square-class kernel for the genuine localization `S₀ ⊆ S`.  This is the
`hker` input that was previously carried abstractly by `LocalizedThirteenInterface`. -/
theorem ker_integer_extension_modTwo (h : S₀ ⊆ S) :
    LinearMap.ker ((inducedMap (integerClassExtension K h).toAdditive).toZModLinearMap 2) =
      Submodule.span (ZMod 2)
        (ClassRankMatrix.modTwoQuot (Additive (ClassGroup (S₀.integer K))) ''
          ((fun v : HeightOneSpectrum R ↦ Additive.ofMul
            (ClassGroup.extendedHom R (S₀.integer K) v.classGroupMk)) '' (S \ S₀))) := by
  exact ker_inducedMap_linear (integerClassExtension K h).toAdditive
    (integer_extendedHom_surjective K h) _ (ker_integerExtension_toAdditive K h)

/-- If the only new primes are the ramified `rᵢ` and their companions `uᵢ`, the
principal identities `2rᵢ+uᵢ=0` leave exactly the span of the ramified classes. -/
theorem ker_integer_extension_modTwo_ramified {n : ℕ} (h : S₀ ⊆ S)
    (vr vu : Fin n → HeightOneSpectrum R)
    (hcover : ((fun v : HeightOneSpectrum R ↦ Additive.ofMul
        (ClassGroup.extendedHom R (S₀.integer K) v.classGroupMk)) '' (S \ S₀)) =
      Set.range (fun i ↦ Additive.ofMul
        (ClassGroup.extendedHom R (S₀.integer K) (vr i).classGroupMk)) ∪
      Set.range (fun i ↦ Additive.ofMul
        (ClassGroup.extendedHom R (S₀.integer K) (vu i).classGroupMk)))
    (hrel : ∀ i,
      (2 : ℕ) • Additive.ofMul (ClassGroup.extendedHom R (S₀.integer K) (vr i).classGroupMk) +
        Additive.ofMul (ClassGroup.extendedHom R (S₀.integer K) (vu i).classGroupMk) = 0) :
    LinearMap.ker ((inducedMap (integerClassExtension K h).toAdditive).toZModLinearMap 2) =
      Submodule.span (ZMod 2) (Set.range fun i ↦ ClassRankMatrix.modTwoQuot
        (Additive (ClassGroup (S₀.integer K)))
        (Additive.ofMul (ClassGroup.extendedHom R (S₀.integer K) (vr i).classGroupMk))) := by
  apply ker_inducedMap_eq_span_ramified (integerClassExtension K h).toAdditive
    (integer_extendedHom_surjective K h)
  · rw [ker_integerExtension_toAdditive K h, hcover]
  · exact hrel

#print axioms Elkies28.CoreExact.ker_integerExtension_toAdditive
#print axioms Elkies28.CoreExact.ker_integer_extension_modTwo
#print axioms Elkies28.CoreExact.ker_integer_extension_modTwo_ramified

end
end Elkies28.CoreExact
