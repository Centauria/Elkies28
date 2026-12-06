import K28CubicCoverage
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Unconditional ordinary generation at the Minkowski cutoff

This file proves the actual ideal-class generation statement, modulo squares,
for degree-one prime ideals below the ordinary Minkowski cutoff.  It uses the
genuine `ClassGroup (NumberField.RingOfIntegers K)`.  For the K28 cubic field,
residue degrees two and three are eliminated by the accepted genuine-ideal
coverage theorem.  No retained-column coverage, small BDF cutoff, GRH, or full
ordinary presentation is asserted.
-/

open IsDedekindDomain
open scoped NumberField nonZeroDivisors Real

namespace Elkies28.OrdinaryGeneration

noncomputable section

/-- The real Minkowski bound used by Mathlib's class-number theorem. -/
def minkowskiBound (K : Type*) [Field K] [NumberField K] : ℝ :=
  (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
    ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K) ^
      Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℤ)|)

/-- The strict ordinary integral cutoff `M < cutoff`. -/
def minkowskiCutoff (K : Type*) [Field K] [NumberField K] : ℕ :=
  ⌊minkowskiBound K⌋₊ + 1

lemma minkowskiBound_lt_cutoff (K : Type*) [Field K] [NumberField K] :
    minkowskiBound K < (minkowskiCutoff K : ℝ) := by
  simpa [minkowskiCutoff] using Nat.lt_floor_add_one (minkowskiBound K)

/-- Minkowski's representative theorem, expressed with the literal
`smallPrimeClasses` set and the ordinary ideal class group. -/
theorem closure_smallPrimeClasses_minkowskiCutoff
    (K : Type*) [Field K] [NumberField K] :
    Subgroup.closure (BDFExact.smallPrimeClasses K (minkowskiCutoff K)) = ⊤ := by
  apply top_unique
  intro C _
  obtain ⟨I, hIclass, hInorm⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  rw [← hIclass]
  change ClassGroup.mk0 I ∈ Subgroup.closure
    (HeightOneSpectrum.classGroupMk '' {v | v.asIdeal.absNorm < minkowskiCutoff K})
  apply ClassGroup.mk0_mem_closure_of_count_eq K 1
  intro v hv
  rw [Units.val_one, map_one, FractionalIdeal.count_one,
    FractionalIdeal.count_coeIdeal K v (nonZeroDivisors.coe_ne_zero I),
    Int.natCast_eq_zero]
  by_contra hne
  apply hv
  change v.asIdeal.absNorm < minkowskiCutoff K
  have hdvd : v.asIdeal ∣ (I : Ideal (𝓞 K)) :=
    (Associates.count_ne_zero_iff_dvd (nonZeroDivisors.coe_ne_zero I)
      v.irreducible).mp hne
  have hle : v.asIdeal.absNorm ≤ (I : Ideal (𝓞 K)).absNorm :=
    Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I)
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd))
  have hle_real : (v.asIdeal.absNorm : ℝ) ≤ ((I : Ideal (𝓞 K)).absNorm : ℝ) := by
    exact_mod_cast hle
  have hreal : (v.asIdeal.absNorm : ℝ) ≤ minkowskiBound K := hle_real.trans hInorm
  exact_mod_cast hreal.trans_lt (minkowskiBound_lt_cutoff K)

lemma toMul_preimage_eq_image_ofMul {C : Type*} [CommGroup C] (B : Set C) :
    Additive.toMul ⁻¹' B = Additive.ofMul '' B := by
  ext x
  constructor
  · intro hx
    exact ⟨Additive.toMul x, hx, by simp⟩
  · rintro ⟨b, hb, rfl⟩
    simpa using hb

/-- The additive closure of an `Additive.ofMul` image is the additive form of
the corresponding multiplicative closure. -/
lemma addSubgroup_closure_image_ofMul {C : Type*} [CommGroup C] (B : Set C) :
    AddSubgroup.closure (Additive.ofMul '' B) = (Subgroup.closure B).toAddSubgroup := by
  rw [Subgroup.toAddSubgroup_closure, toMul_preimage_eq_image_ofMul]

/-- Equal multiplicative spans induce equal mod-square spans, with the genuine
`F2Duality.twoSpan` definition including every doubled class on both sides. -/
theorem twoSpan_image_ofMul_eq_of_closure {C : Type*} [CommGroup C] {A B : Set C}
    (h : Subgroup.closure A = Subgroup.closure B) :
    F2Duality.twoSpan (Additive C) (Additive.ofMul '' A) =
      F2Duality.twoSpan (Additive C) (Additive.ofMul '' B) := by
  unfold F2Duality.twoSpan
  rw [AddSubgroup.closure_union, AddSubgroup.closure_union,
    addSubgroup_closure_image_ofMul, addSubgroup_closure_image_ofMul, h]

/-- At every cutoff in the actual K28 cubic field, using all prime ideals or
only their prime-norm (degree-one) replacements gives the same subgroup of the
ordinary class group. -/
theorem k28_closure_smallPrimeClasses_eq_primeNorm (T : ℕ) :
    Subgroup.closure (BDFExact.smallPrimeClasses K28Cubic.K T) =
      Subgroup.closure (K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K T) := by
  apply le_antisymm
  · exact (Subgroup.closure_le _).mpr
      (K28BFDCoverage.smallPrimeClasses_subset_closure_primeNorm T)
  · apply Subgroup.closure_mono
    rintro _ ⟨v, ⟨hv, -⟩, rfl⟩
    exact ⟨v, hv, rfl⟩

/-- The same cubic residue-degree reduction in the literal mod-square
generation object.  Neither side is asserted to be `⊤`. -/
theorem k28_twoSpan_smallPrimeClasses_eq_primeNorm (T : ℕ) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K T) =
      F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        (Additive.ofMul '' K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K T) := by
  exact twoSpan_image_ofMul_eq_of_closure (k28_closure_smallPrimeClasses_eq_primeNorm T)

/-- In the actual K28 cubic field, degree-one prime ideals below the strict
Minkowski cutoff generate the whole ordinary ideal class group.  No analytic
hypothesis is used. -/
theorem k28_closure_primeNormSmall_minkowskiCutoff :
    Subgroup.closure (K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K
      (minkowskiCutoff K28Cubic.K)) = ⊤ := by
  rw [← k28_closure_smallPrimeClasses_eq_primeNorm]
  exact closure_smallPrimeClasses_minkowskiCutoff K28Cubic.K

/-- In the actual K28 cubic field, degree-one prime ideals below the strict
Minkowski cutoff generate the entire ordinary ideal class group modulo squares.
The cutoff is deliberately the huge Minkowski cutoff, not `200440`. -/
theorem k28_twoSpan_primeNormSmall_minkowskiCutoff :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul ''
        K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K
          (minkowskiCutoff K28Cubic.K)) = ⊤ := by
  apply BDFExact.twoSpan_of_bdf_small_prime_generation
    (minkowskiCutoff K28Cubic.K)
    (K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K
      (minkowskiCutoff K28Cubic.K))
    (closure_smallPrimeClasses_minkowskiCutoff K28Cubic.K)
  exact K28BFDCoverage.smallPrimeClasses_subset_closure_primeNorm
    (minkowskiCutoff K28Cubic.K)

#print sig minkowskiBound
#print sig minkowskiCutoff
#print sig closure_smallPrimeClasses_minkowskiCutoff
#print axioms closure_smallPrimeClasses_minkowskiCutoff
#print sig twoSpan_image_ofMul_eq_of_closure
#print axioms twoSpan_image_ofMul_eq_of_closure
#print sig k28_closure_smallPrimeClasses_eq_primeNorm
#print axioms k28_closure_smallPrimeClasses_eq_primeNorm
#print sig k28_twoSpan_smallPrimeClasses_eq_primeNorm
#print axioms k28_twoSpan_smallPrimeClasses_eq_primeNorm
#print sig k28_closure_primeNormSmall_minkowskiCutoff
#print axioms k28_closure_primeNormSmall_minkowskiCutoff
#print sig k28_twoSpan_primeNormSmall_minkowskiCutoff
#print axioms k28_twoSpan_primeNormSmall_minkowskiCutoff

end
end Elkies28.OrdinaryGeneration
