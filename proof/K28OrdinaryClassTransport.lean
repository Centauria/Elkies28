import K28SmallResidueFactor

/-!
# Transport of the ordinary K28 class presentation

This file concerns only the actual-object interface between the normalized-factor
integral closure and `NumberField.RingOfIntegers K28Cubic.K`. For an arbitrary
family of genuine ordinary primes on the literal retained index type, it defines
the associated free-class map and proves that the normalized-factor and ordinary
presentations have the same kernels. It also transports mod-square generation
and integral row-module exactness as *equivalences*. Neither property is assumed
or proved here.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28OrdinaryClassTransport

noncomputable section

open Elkies28.FactorRingTransport
open Elkies28.K28SmallResidueTwo.Factor

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The additive form of the accepted ring-equivariant ordinary class-group
isomorphism. -/
noncomputable def factorClassGroupAddEquiv_K28 :
    Additive (ClassGroup FactorIntegers) ≃+
      Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  factorClassGroupEquiv_K28.toAdditive

/-- A prime family on the genuine maximal order, transported to the accepted
normalized-factor model. -/
noncomputable def factorPrime {ι : Type*}
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    ι → HeightOneSpectrum FactorIntegers :=
  fun i => factorHeightOneSpectrumEquiv_K28.symm (prime i)

/-- Classes of an actual maximal-order prime family in additive notation. -/
noncomputable def ordinaryClass {ι : Type*}
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    ι → Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  fun i => Additive.ofMul (prime i).classGroupMk

/-- Classes of the transported family in the normalized-factor class group. -/
noncomputable def factorClass {ι : Type*}
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    ι → Additive (ClassGroup FactorIntegers) :=
  fun i => Additive.ofMul (factorPrime prime i).classGroupMk

/-- Compatibility of prime classes with the actual class-group equivalence. -/
theorem factorClassGroupAddEquiv_factorClass {ι : Type*}
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) (i : ι) :
    factorClassGroupAddEquiv_K28 (factorClass prime i) = ordinaryClass prime i := by
  exact factorClassGroupEquiv_transport (prime i)

/-- The integral free-class map on a genuine maximal-order prime family. -/
noncomputable def ordinaryPi {ι : Type*} [Fintype ι]
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    (ι → ℤ) →ₗ[ℤ] Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  ∑ i, (LinearMap.proj i).smulRight (ordinaryClass prime i)

/-- The same free-class map after transport to the normalized-factor model. -/
noncomputable def factorPi {ι : Type*} [Fintype ι]
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    (ι → ℤ) →ₗ[ℤ] Additive (ClassGroup FactorIntegers) :=
  ∑ i, (LinearMap.proj i).smulRight (factorClass prime i)

@[simp] theorem ordinaryPi_apply {ι : Type*} [Fintype ι]
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) (x : ι → ℤ) :
    ordinaryPi prime x = ∑ i, x i • ordinaryClass prime i := by
  simp [ordinaryPi]

@[simp] theorem factorPi_apply {ι : Type*} [Fintype ι]
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) (x : ι → ℤ) :
    factorPi prime x = ∑ i, x i • factorClass prime i := by
  simp [factorPi]

/-- The two integral free-class maps agree under the actual class-group
isomorphism. -/
theorem ordinaryPi_eq_map_factorPi {ι : Type*} [Fintype ι]
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) (x : ι → ℤ) :
    ordinaryPi prime x = factorClassGroupAddEquiv_K28 (factorPi prime x) := by
  rw [ordinaryPi_apply, factorPi_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_zsmul, factorClassGroupAddEquiv_factorClass]

/-- Transport of vanishing of an individual integral class relation. -/
theorem ordinaryPi_eq_zero_iff {ι : Type*} [Fintype ι]
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) (x : ι → ℤ) :
    ordinaryPi prime x = 0 ↔ factorPi prime x = 0 := by
  rw [ordinaryPi_eq_map_factorPi]
  exact factorClassGroupAddEquiv_K28.map_eq_zero_iff

/-- The normalized-factor and genuine ordinary free-class maps have literally
the same integral kernel in `(ι → ℤ)`. -/
theorem ordinaryPi_ker_eq_factorPi_ker {ι : Type*} [Fintype ι]
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    LinearMap.ker (ordinaryPi prime) = LinearMap.ker (factorPi prime) := by
  ext x
  exact ordinaryPi_eq_zero_iff prime x

/-- Transport of simultaneous row relations. -/
theorem ordinaryPi_rows_eq_zero_iff {ι ρ : Type*} [Fintype ι]
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) (rows : ρ → (ι → ℤ)) :
    (∀ r, ordinaryPi prime (rows r) = 0) ↔
      (∀ r, factorPi prime (rows r) = 0) := by
  simp only [ordinaryPi_eq_zero_iff]

/-- Transport of mod-square generation across an additive isomorphism. This is
a proposition-level equivalence; neither side is postulated. -/
theorem twoSpan_range_eq_top_iff_of_addEquiv {C D : Type*}
    [AddCommGroup C] [AddCommGroup D] {ι : Type*}
    (e : C ≃+ D) (f : ι → C) :
    F2Duality.twoSpan D (Set.range (fun i => e (f i))) = ⊤ ↔
      F2Duality.twoSpan C (Set.range f) = ⊤ := by
  constructor
  · intro h
    rw [F2Duality.twoSpan_eq_top_iff_forall_char] at h ⊢
    intro χ hχ
    let ψ : D →+ ZMod 2 := χ.comp e.symm.toAddMonoidHom
    have hψ : ∀ s ∈ Set.range (fun i => e (f i)), ψ s = 0 := by
      rintro s ⟨i, rfl⟩
      change χ (e.symm (e (f i))) = 0
      rw [e.symm_apply_apply]
      exact hχ (f i) ⟨i, rfl⟩
    have hzero := h ψ hψ
    ext x
    have hx := DFunLike.congr_fun hzero (e x)
    change χ (e.symm (e x)) = 0 at hx
    simpa using hx
  · intro h
    rw [F2Duality.twoSpan_eq_top_iff_forall_char] at h ⊢
    intro χ hχ
    let ψ : C →+ ZMod 2 := χ.comp e.toAddMonoidHom
    have hψ : ∀ s ∈ Set.range f, ψ s = 0 := by
      rintro s ⟨i, rfl⟩
      change χ (e (f i)) = 0
      exact hχ (e (f i)) ⟨i, rfl⟩
    have hzero := h ψ hψ
    ext y
    have hy := DFunLike.congr_fun hzero (e.symm y)
    change χ (e (e.symm y)) = 0 at hy
    simpa using hy

/-- Mod-square generation in the normalized-factor model is equivalent to the
actual ordinary target, for the same underlying prime family. -/
theorem ordinary_twoSpan_eq_top_iff_factor {ι : Type*}
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        (Set.range (ordinaryClass prime)) = ⊤ ↔
      F2Duality.twoSpan (Additive (ClassGroup FactorIntegers))
        (Set.range (factorClass prime)) = ⊤ := by
  have hfun : (fun i => factorClassGroupAddEquiv_K28 (factorClass prime i)) =
      ordinaryClass prime := by
    funext i
    exact factorClassGroupAddEquiv_factorClass prime i
  rw [← hfun]
  exact twoSpan_range_eq_top_iff_of_addEquiv
    factorClassGroupAddEquiv_K28 (factorClass prime)

/-- The integral submodule generated by a family of rows. -/
def rowRelationSubmodule {ι ρ : Type*} (rows : ρ → (ι → ℤ)) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ (Set.range rows)

/-- Exactness of the integral row presentation is preserved by the actual
class-group equivalence. This is only a transport theorem, not a saturation,
class-number, or exactness proof. -/
theorem ordinary_exactness_iff_factor_exactness
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (rows : Fin 149155 → (Fin 92638 → ℤ)) :
    LinearMap.ker (ordinaryPi prime) = rowRelationSubmodule rows ↔
      LinearMap.ker (factorPi prime) = rowRelationSubmodule rows := by
  rw [ordinaryPi_ker_eq_factorPi_ker]

/-- Literal-size simultaneous raw-row relation statement, with exactly the
ordinary maximal-order class group on the left. -/
theorem ordinary_149155_rows_eq_zero_iff_factor
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (rows : Fin 149155 → (Fin 92638 → ℤ)) :
    (∀ r, ordinaryPi prime (rows r) = 0) ↔
      (∀ r, factorPi prime (rows r) = 0) :=
  ordinaryPi_rows_eq_zero_iff prime rows

/-- Literal-size ordinary mod-square generation statement, equivalent to its
normalized-factor counterpart. -/
theorem ordinary_92638_twoSpan_eq_top_iff_factor
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        (Set.range (ordinaryClass prime)) = ⊤ ↔
      F2Duality.twoSpan (Additive (ClassGroup FactorIntegers))
        (Set.range (factorClass prime)) = ⊤ :=
  ordinary_twoSpan_eq_top_iff_factor prime

end
end Elkies28.K28OrdinaryClassTransport

#print sig Elkies28.K28OrdinaryClassTransport.factorClassGroupAddEquiv_K28
#print sig Elkies28.K28OrdinaryClassTransport.factorPrime
#print sig Elkies28.K28OrdinaryClassTransport.ordinaryClass
#print sig Elkies28.K28OrdinaryClassTransport.factorClass
#print sig Elkies28.K28OrdinaryClassTransport.factorClassGroupAddEquiv_factorClass
#print sig Elkies28.K28OrdinaryClassTransport.ordinaryPi
#print sig Elkies28.K28OrdinaryClassTransport.factorPi
#print sig Elkies28.K28OrdinaryClassTransport.ordinaryPi_apply
#print sig Elkies28.K28OrdinaryClassTransport.factorPi_apply
#print sig Elkies28.K28OrdinaryClassTransport.ordinaryPi_eq_map_factorPi
#print sig Elkies28.K28OrdinaryClassTransport.ordinaryPi_eq_zero_iff
#print sig Elkies28.K28OrdinaryClassTransport.ordinaryPi_ker_eq_factorPi_ker
#print sig Elkies28.K28OrdinaryClassTransport.ordinaryPi_rows_eq_zero_iff
#print sig Elkies28.K28OrdinaryClassTransport.twoSpan_range_eq_top_iff_of_addEquiv
#print sig Elkies28.K28OrdinaryClassTransport.ordinary_twoSpan_eq_top_iff_factor
#print sig Elkies28.K28OrdinaryClassTransport.rowRelationSubmodule
#print sig Elkies28.K28OrdinaryClassTransport.ordinary_exactness_iff_factor_exactness
#print sig Elkies28.K28OrdinaryClassTransport.ordinary_149155_rows_eq_zero_iff_factor
#print sig Elkies28.K28OrdinaryClassTransport.ordinary_92638_twoSpan_eq_top_iff_factor

#print axioms Elkies28.K28OrdinaryClassTransport.factorClassGroupAddEquiv_K28
#print axioms Elkies28.K28OrdinaryClassTransport.factorPrime
#print axioms Elkies28.K28OrdinaryClassTransport.ordinaryClass
#print axioms Elkies28.K28OrdinaryClassTransport.factorClass
#print axioms Elkies28.K28OrdinaryClassTransport.factorClassGroupAddEquiv_factorClass
#print axioms Elkies28.K28OrdinaryClassTransport.ordinaryPi
#print axioms Elkies28.K28OrdinaryClassTransport.factorPi
#print axioms Elkies28.K28OrdinaryClassTransport.ordinaryPi_apply
#print axioms Elkies28.K28OrdinaryClassTransport.factorPi_apply
#print axioms Elkies28.K28OrdinaryClassTransport.ordinaryPi_eq_map_factorPi
#print axioms Elkies28.K28OrdinaryClassTransport.ordinaryPi_eq_zero_iff
#print axioms Elkies28.K28OrdinaryClassTransport.ordinaryPi_ker_eq_factorPi_ker
#print axioms Elkies28.K28OrdinaryClassTransport.ordinaryPi_rows_eq_zero_iff
#print axioms Elkies28.K28OrdinaryClassTransport.twoSpan_range_eq_top_iff_of_addEquiv
#print axioms Elkies28.K28OrdinaryClassTransport.ordinary_twoSpan_eq_top_iff_factor
#print axioms Elkies28.K28OrdinaryClassTransport.rowRelationSubmodule
#print axioms Elkies28.K28OrdinaryClassTransport.ordinary_exactness_iff_factor_exactness
#print axioms Elkies28.K28OrdinaryClassTransport.ordinary_149155_rows_eq_zero_iff_factor
#print axioms Elkies28.K28OrdinaryClassTransport.ordinary_92638_twoSpan_eq_top_iff_factor
