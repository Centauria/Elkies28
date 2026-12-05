import K28SmallResidueThirteen
import FactorRingTransport

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28SmallResidueTwo

noncomputable section

open scoped Classical

namespace Factor

open Elkies28.FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The residue-degree-one prime above seven on the actual normalized-factor integers. -/
noncomputable def sevenVOne : HeightOneSpectrum FactorIntegers :=
  (HeightOneSpectrum.equivOfRingEquiv factorIntegersRingEquiv_K28).symm Seven.vOne

/-- The residue-degree-two prime above seven on the actual normalized-factor integers. -/
noncomputable def sevenVTwo : HeightOneSpectrum FactorIntegers :=
  (HeightOneSpectrum.equivOfRingEquiv factorIntegersRingEquiv_K28).symm Seven.vTwo

/-- The residue-degree-one prime above eleven on the actual normalized-factor integers. -/
noncomputable def elevenVOne : HeightOneSpectrum FactorIntegers :=
  (HeightOneSpectrum.equivOfRingEquiv factorIntegersRingEquiv_K28).symm Eleven.vOne

/-- The residue-degree-two prime above eleven on the actual normalized-factor integers. -/
noncomputable def elevenVTwo : HeightOneSpectrum FactorIntegers :=
  (HeightOneSpectrum.equivOfRingEquiv factorIntegersRingEquiv_K28).symm Eleven.vTwo

/-- The residue-degree-one prime above thirteen on the actual normalized-factor integers. -/
noncomputable def thirteenVOne : HeightOneSpectrum FactorIntegers :=
  (HeightOneSpectrum.equivOfRingEquiv factorIntegersRingEquiv_K28).symm Thirteen.vOne

/-- The residue-degree-two prime above thirteen on the actual normalized-factor integers. -/
noncomputable def thirteenVTwo : HeightOneSpectrum FactorIntegers :=
  (HeightOneSpectrum.equivOfRingEquiv factorIntegersRingEquiv_K28).symm Thirteen.vTwo

/-- Transport of a K28 prime class to the normalized-factor class group. -/
lemma factorClassGroupEquiv_transport (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    factorClassGroupEquiv_K28
      (((HeightOneSpectrum.equivOfRingEquiv factorIntegersRingEquiv_K28).symm v).classGroupMk) =
        v.classGroupMk := by
  rw [factorClassGroupEquiv_K28, HeightOneSpectrum.classGroupMk,
    HeightOneSpectrum.classGroupMk, ClassGroup.mulEquiv_mk0]
  apply congrArg (fun I : (Ideal (𝓞 K28Cubic.K))⁰ => ClassGroup.mk0 I)
  apply Subtype.ext
  exact Ideal.map_comap_eq_self_of_equiv factorIntegersRingEquiv_K28 v.asIdeal

lemma sevenVOne_transport :
    factorClassGroupEquiv_K28 sevenVOne.classGroupMk = Seven.vOne.classGroupMk :=
  factorClassGroupEquiv_transport Seven.vOne

lemma sevenVTwo_transport :
    factorClassGroupEquiv_K28 sevenVTwo.classGroupMk = Seven.vTwo.classGroupMk :=
  factorClassGroupEquiv_transport Seven.vTwo

lemma elevenVOne_transport :
    factorClassGroupEquiv_K28 elevenVOne.classGroupMk = Eleven.vOne.classGroupMk :=
  factorClassGroupEquiv_transport Eleven.vOne

lemma elevenVTwo_transport :
    factorClassGroupEquiv_K28 elevenVTwo.classGroupMk = Eleven.vTwo.classGroupMk :=
  factorClassGroupEquiv_transport Eleven.vTwo

lemma thirteenVOne_transport :
    factorClassGroupEquiv_K28 thirteenVOne.classGroupMk = Thirteen.vOne.classGroupMk :=
  factorClassGroupEquiv_transport Thirteen.vOne

lemma thirteenVTwo_transport :
    factorClassGroupEquiv_K28 thirteenVTwo.classGroupMk = Thirteen.vTwo.classGroupMk :=
  factorClassGroupEquiv_transport Thirteen.vTwo

private lemma factor_ideal_factorization_of_k28 (p : ℕ)
    (v₁ v₂ : HeightOneSpectrum (𝓞 K28Cubic.K))
    (h : Ideal.span {(p : 𝓞 K28Cubic.K)} = v₁.asIdeal * v₂.asIdeal) :
    Ideal.span {(p : FactorIntegers)} =
      ((HeightOneSpectrum.equivOfRingEquiv factorIntegersRingEquiv_K28).symm v₁).asIdeal *
      ((HeightOneSpectrum.equivOfRingEquiv factorIntegersRingEquiv_K28).symm v₂).asIdeal := by
  let e := factorIntegersRingEquiv_K28
  have hmap : Ideal.map (e : FactorIntegers →+* 𝓞 K28Cubic.K)
      (Ideal.span {(p : FactorIntegers)}) =
      Ideal.map (e : FactorIntegers →+* 𝓞 K28Cubic.K)
        (((HeightOneSpectrum.equivOfRingEquiv e).symm v₁).asIdeal *
          ((HeightOneSpectrum.equivOfRingEquiv e).symm v₂).asIdeal) := by
    rw [Ideal.map_mul]
    change Ideal.map (e : FactorIntegers →+* 𝓞 K28Cubic.K)
        (Ideal.span {(p : FactorIntegers)}) =
      Ideal.map (e : FactorIntegers →+* 𝓞 K28Cubic.K)
        (Ideal.comap (e : FactorIntegers →+* 𝓞 K28Cubic.K) v₁.asIdeal) *
        Ideal.map (e : FactorIntegers →+* 𝓞 K28Cubic.K)
          (Ideal.comap (e : FactorIntegers →+* 𝓞 K28Cubic.K) v₂.asIdeal)
    have h1 := Ideal.map_comap_of_surjective (e : FactorIntegers →+* 𝓞 K28Cubic.K)
      (EquivLike.surjective e) v₁.asIdeal
    have h2 := Ideal.map_comap_of_surjective (e : FactorIntegers →+* 𝓞 K28Cubic.K)
      (EquivLike.surjective e) v₂.asIdeal
    rw [h1, h2]
    simpa [Ideal.map_span] using h
  have ht := congrArg
    (fun I : Ideal (𝓞 K28Cubic.K) => Ideal.map (e.symm : (𝓞 K28Cubic.K) →+* FactorIntegers) I)
    hmap
  simpa only [Ideal.map_of_equiv] using ht

/-- The seven-adic ideal decomposition on the actual normalized-factor integers. -/
theorem factor_seven_ideal_factorization :
    Ideal.span {(7 : FactorIntegers)} = sevenVOne.asIdeal * sevenVTwo.asIdeal :=
  factor_ideal_factorization_of_k28 7 Seven.vOne Seven.vTwo Seven.seven_ideal_factorization

/-- The eleven-adic ideal decomposition on the actual normalized-factor integers. -/
theorem factor_eleven_ideal_factorization :
    Ideal.span {(11 : FactorIntegers)} = elevenVOne.asIdeal * elevenVTwo.asIdeal :=
  factor_ideal_factorization_of_k28 11 Eleven.vOne Eleven.vTwo Eleven.eleven_ideal_factorization

/-- The thirteen-adic ideal decomposition on the actual normalized-factor integers. -/
theorem factor_thirteen_ideal_factorization :
    Ideal.span {(13 : FactorIntegers)} = thirteenVOne.asIdeal * thirteenVTwo.asIdeal :=
  factor_ideal_factorization_of_k28 13 Thirteen.vOne Thirteen.vTwo
    Thirteen.thirteen_ideal_factorization

/-- The seven-adic class relation on the actual normalized-factor integers. -/
theorem factor_seven_classGroup_relation :
    sevenVOne.classGroupMk * sevenVTwo.classGroupMk = 1 := by
  apply factorClassGroupEquiv_K28.injective
  rw [map_mul, map_one, sevenVOne_transport, sevenVTwo_transport,
    Seven.seven_classGroup_relation]

/-- The eleven-adic class relation on the actual normalized-factor integers. -/
theorem factor_eleven_classGroup_relation :
    elevenVOne.classGroupMk * elevenVTwo.classGroupMk = 1 := by
  apply factorClassGroupEquiv_K28.injective
  rw [map_mul, map_one, elevenVOne_transport, elevenVTwo_transport,
    Eleven.eleven_classGroup_relation]

/-- The thirteen-adic class relation on the actual normalized-factor integers. -/
theorem factor_thirteen_classGroup_relation :
    thirteenVOne.classGroupMk * thirteenVTwo.classGroupMk = 1 := by
  apply factorClassGroupEquiv_K28.injective
  rw [map_mul, map_one, thirteenVOne_transport, thirteenVTwo_transport,
    Thirteen.thirteen_classGroup_relation]

private lemma ofMul_mem_twoSpan_singleton_of_mul_eq_one
    (x y : ClassGroup FactorIntegers) (hxy : x * y = 1) :
    Additive.ofMul y ∈ F2Duality.twoSpan (Additive (ClassGroup FactorIntegers))
      {Additive.ofMul x} := by
  have h : Additive.ofMul x + Additive.ofMul y = 0 := by
    change Additive.ofMul (x * y) = 0
    rw [hxy]
    rfl
  have hy : Additive.ofMul y = -Additive.ofMul x := by
    calc
      _ = 0 + Additive.ofMul y := (zero_add _).symm
      _ = (-Additive.ofMul x + Additive.ofMul x) + Additive.ofMul y := by rw [neg_add_cancel]
      _ = -Additive.ofMul x + (Additive.ofMul x + Additive.ofMul y) := add_assoc _ _ _
      _ = -Additive.ofMul x := by rw [h, add_zero]
  rw [hy]
  exact AddSubgroup.neg_mem _ (F2Duality.subset_twoSpan _ (Set.mem_singleton _))

/-- Square-class elimination above seven on the actual normalized-factor integers. -/
theorem factor_seven_vTwo_mem_twoSpan_vOne :
    Additive.ofMul sevenVTwo.classGroupMk ∈
      F2Duality.twoSpan (Additive (ClassGroup FactorIntegers))
        {Additive.ofMul sevenVOne.classGroupMk} :=
  ofMul_mem_twoSpan_singleton_of_mul_eq_one _ _ factor_seven_classGroup_relation

/-- Square-class elimination above eleven on the actual normalized-factor integers. -/
theorem factor_eleven_vTwo_mem_twoSpan_vOne :
    Additive.ofMul elevenVTwo.classGroupMk ∈
      F2Duality.twoSpan (Additive (ClassGroup FactorIntegers))
        {Additive.ofMul elevenVOne.classGroupMk} :=
  ofMul_mem_twoSpan_singleton_of_mul_eq_one _ _ factor_eleven_classGroup_relation

/-- Square-class elimination above thirteen on the actual normalized-factor integers. -/
theorem factor_thirteen_vTwo_mem_twoSpan_vOne :
    Additive.ofMul thirteenVTwo.classGroupMk ∈
      F2Duality.twoSpan (Additive (ClassGroup FactorIntegers))
        {Additive.ofMul thirteenVOne.classGroupMk} :=
  ofMul_mem_twoSpan_singleton_of_mul_eq_one _ _ factor_thirteen_classGroup_relation

end Factor

end
end Elkies28.K28SmallResidueTwo

#print sig Elkies28.K28SmallResidueTwo.Factor.factor_seven_classGroup_relation
#print sig Elkies28.K28SmallResidueTwo.Factor.factor_eleven_classGroup_relation
#print sig Elkies28.K28SmallResidueTwo.Factor.factor_thirteen_classGroup_relation
#print sig Elkies28.K28SmallResidueTwo.Factor.factor_seven_vTwo_mem_twoSpan_vOne
#print sig Elkies28.K28SmallResidueTwo.Factor.factor_eleven_vTwo_mem_twoSpan_vOne
#print sig Elkies28.K28SmallResidueTwo.Factor.factor_thirteen_vTwo_mem_twoSpan_vOne
#print axioms Elkies28.K28SmallResidueTwo.Factor.factor_seven_classGroup_relation
#print axioms Elkies28.K28SmallResidueTwo.Factor.factor_eleven_classGroup_relation
#print axioms Elkies28.K28SmallResidueTwo.Factor.factor_thirteen_classGroup_relation
#print axioms Elkies28.K28SmallResidueTwo.Factor.factor_seven_vTwo_mem_twoSpan_vOne
#print axioms Elkies28.K28SmallResidueTwo.Factor.factor_eleven_vTwo_mem_twoSpan_vOne
#print axioms Elkies28.K28SmallResidueTwo.Factor.factor_thirteen_vTwo_mem_twoSpan_vOne
