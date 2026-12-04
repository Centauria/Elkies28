/-
Rational bad-prime units inside the actual factor-prime unit space.

The scalar map uses the literal bad-prime set and the literal primes-above set.
No cardinality hypothesis and no comparison with a canonical Selmer group occurs.
-/
import NormUnitRank
import NormSquareSplitting

open Polynomial WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

namespace Elkies28.ScalarNormImage

open Elkies28.NormalFactor Elkies28.E28Norm NumberField

noncomputable section

local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (AdjoinRoot (e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) e28Factor

abbrev BasePrimes : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)

abbrev ExtensionPrimes : Set (HeightOneSpectrum
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)) :=
  FactorPrimesAbove ElkiesDescent.e28Normal BasePrimes e28Factor

abbrev FactorField := AdjoinRoot (e28Factor : Polynomial ℚ)

/-- Constants supported at the base bad primes are supported at its actual factor
primes above.  The proof uses the ramified valuation identity, not a prime count. -/
noncomputable def scalarSUnitMap : BasePrimes.unit ℚ →* ExtensionPrimes.unit FactorField where
  toFun x :=
    ⟨Units.map (algebraMap ℚ FactorField).toMonoidHom x.1, by
      intro w hw
      have hv : (w.under (𝓞 ℚ)).valuation ℚ (x.1 : ℚˣ) = 1 :=
        x.property _ (ElkiesDescent.e28Normal.under_notMem_of_notMem_primesAbove
          (𝓞 ℚ) e28Factor hw)
      change w.valuation FactorField (algebraMap ℚ FactorField ((x.1 : ℚˣ) : ℚ)) = 1
      have heq := ElkiesDescent.e28Normal.valuation_algebraMap_eq
        (𝓞 ℚ) e28Factor w ((x.1 : ℚˣ) : ℚ)
      rw [hv, one_pow] at heq
      exact heq.symm⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Units.map (algebraMap ℚ FactorField).toMonoidHom)
  map_mul' x y := by
    apply Subtype.ext
    exact map_mul (Units.map (algebraMap ℚ FactorField).toMonoidHom) x.1 y.1

/-- The scalar map on S-unit square classes. -/
noncomputable def scalarSquareClassMap :
    Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes →*
      Elkies28.NormUnitClass.UnitSquareClasses (F := FactorField) ExtensionPrimes :=
  QuotientGroup.map _ _ scalarSUnitMap (by
    intro x hx
    change scalarSUnitMap x ∈ (powMonoidHom 2 :
      ExtensionPrimes.unit FactorField →* ExtensionPrimes.unit FactorField).range
    obtain ⟨y, rfl⟩ := hx
    refine ⟨scalarSUnitMap y, ?_⟩
    exact (map_pow scalarSUnitMap y 2).symm)

/-- The unique normalized factor is the original cubic polynomial. -/
theorem e28Factor_coe : (e28Factor : Polynomial ℚ) = ElkiesDescent.e28Normal.f :=
  Polynomial.Factors.coe_eq e28Normal_f_irreducible ElkiesDescent.e28Normal.monic_f e28Factor

/-- The actual factor field is cubic. -/
theorem finrank_factorField : Module.finrank ℚ FactorField = 3 := by
  rw [(AdjoinRoot.powerBasis e28Factor.irreducible.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, e28Factor_coe, ElkiesDescent.e28Normal.natDegree_f]

/-- The ordinary square class represented by a base S-unit. -/
noncomputable def baseUnitSquareToModPow :
    Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes →* Units.modPow ℚ 2 :=
  (selmerGroup (R := 𝓞 ℚ) (K := ℚ) (S := BasePrimes) (n := 2)).subtype.comp
    (sUnitModPowToSelmer ℚ BasePrimes 2)

/-- On base S-unit square classes, extension of constants followed by the actual
factor norm is the identity.  This is the cubic identity `N(c) = c^3`. -/
theorem unitNormClass_comp_scalarSquareClassMap :
    (Elkies28.NormUnitClass.unitNormClass
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).comp
        scalarSquareClassMap = baseUnitSquareToModPow := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | H u =>
    change Units.modPow.map (Algebra.norm ℚ) 2
      (QuotientGroup.mk ((scalarSUnitMap u).1 : FactorFieldˣ)) = QuotientGroup.mk u.1
    rw [Units.modPow.map_mk]
    apply (Units.modPow.mk_eq_mk_iff 2).mpr
    refine ⟨u.1⁻¹, ?_⟩
    have hnorm : Algebra.norm ℚ
        (algebraMap ℚ FactorField ((u.1 : ℚˣ) : ℚ)) = ((u.1 : ℚˣ) : ℚ) ^ 3 := by
      rw [Algebra.norm_algebraMap, finrank_factorField]
    have ha : Units.map (Algebra.norm ℚ)
        (Units.map (algebraMap ℚ FactorField).toMonoidHom u.1) = u.1 ^ 3 := by
      apply Units.ext
      simpa using hnorm
    change u.1 = Units.map (Algebra.norm ℚ)
      (Units.map (algebraMap ℚ FactorField).toMonoidHom u.1) * u.1⁻¹ ^ 2
    rw [ha]
    group

/-- The base S-unit square classes inject into the closed group, hence their
ordinary square-class map is injective. -/
theorem baseUnitSquareToModPow_injective : Function.Injective baseUnitSquareToModPow := by
  intro x y h
  apply BKClosed.injective_sUnitModPowToSelmer_two BasePrimes
  apply Subtype.ext
  exact h

/-- The base square classes as a subgroup of the actual norm range. -/
noncomputable def baseUnitToNormRange :
    Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes →*
      (Elkies28.NormUnitClass.unitNormClass
        (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range :=
  baseUnitSquareToModPow.codRestrict _ (fun x => by
    refine ⟨scalarSquareClassMap x, ?_⟩
    exact DFunLike.congr_fun unitNormClass_comp_scalarSquareClassMap x)

theorem baseUnitToNormRange_injective : Function.Injective baseUnitToNormRange := by
  intro x y h
  have hval := congrArg Subtype.val h
  change baseUnitSquareToModPow x = baseUnitSquareToModPow y at hval
  exact baseUnitSquareToModPow_injective hval

/-- The previous injection, viewed over the finite field with two elements. -/
noncomputable def baseUnitToNormRangeLinear :
    letI : Module (ZMod 2) (Additive
      (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
      Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
    letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.unitNormClass
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range) :=
      Elkies28.NormUnitClass.unitNormRangeZMod2Module
        (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes
    Additive (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes) →ₗ[ZMod 2]
      Additive (Elkies28.NormUnitClass.unitNormClass
        (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range := by
  letI : Module (ZMod 2) (Additive
    (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
    Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
  letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.unitNormClass
    (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range) :=
    Elkies28.NormUnitClass.unitNormRangeZMod2Module
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes
  exact baseUnitToNormRange.toAdditive.toZModLinearMap 2

theorem finrank_base_le_dimUnitNormRange :
    letI : Module (ZMod 2) (Additive
      (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
      Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
    Module.finrank (ZMod 2) (Additive
      (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) ≤
    Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes := by
  letI : Module (ZMod 2) (Additive
    (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
    Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
  letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.unitNormClass
    (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range) :=
    Elkies28.NormUnitClass.unitNormRangeZMod2Module
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes
  letI : IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)ˣ :=
    NumberField.fg_units_integralClosure ℚ FactorField
  letI : Module.IsTorsionFree (𝓞 ℚ)
      (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
    ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ) e28Factor
  have hT : ExtensionPrimes.Finite := HeightOneSpectrum.primesAbove_finite (𝓞 ℚ)
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))
  letI : Finite (Elkies28.NormUnitClass.UnitSquareClasses (F := FactorField)
    ExtensionPrimes) := Elkies28.NormUnitClass.finite_unitSquareClasses ExtensionPrimes hT
  letI : Finite (Elkies28.NormUnitClass.unitNormClass
    (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range :=
    Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  change Module.finrank (ZMod 2) (Additive
    (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) ≤
    Module.finrank (ZMod 2) (Additive (Elkies28.NormUnitClass.unitNormClass
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range)
  apply LinearMap.finrank_le_finrank_of_injective (f := baseUnitToNormRangeLinear)
  intro x y h
  exact baseUnitToNormRange_injective h

/-- The negative base S-unit. -/
noncomputable def negOneBaseSUnit : BasePrimes.unit ℚ :=
  ⟨-1, by intro v hv; simp⟩

/-- Its class in the two-torsion submodule. -/
noncomputable def negOneBaseTorsion :
    Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ)) 2 := by
  refine ⟨Additive.ofMul negOneBaseSUnit, AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩
  have hsq : negOneBaseSUnit ^ 2 = 1 := by apply Subtype.ext; ext; simp [negOneBaseSUnit]
  simpa [pow_two, two_nsmul] using congrArg Additive.ofMul hsq

/-- For the rational numbers the two-torsion of every S-unit group is exactly
`{1,-1}`, independently of S. -/
theorem natCard_baseTorsion_two :
    Nat.card (Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ)) 2) = 2 := by
  letI : Finite (Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ)) 2) :=
    BKClosed.finite_torsion_two_sUnit ℚ BasePrimes
  have hne : negOneBaseTorsion ≠ 0 := by
    intro h
    have hh := congrArg (fun z : Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ)) 2 =>
      (((Additive.toMul z.1 : BasePrimes.unit ℚ) : ℚˣ) : ℚ)) h
    norm_num [negOneBaseTorsion, negOneBaseSUnit] at hh
  letI : Nontrivial (Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ)) 2) :=
    ⟨⟨negOneBaseTorsion, 0, hne⟩⟩
  exact le_antisymm (SelmerUnitClass.natCard_sUnit_torsion_two_le ℚ BasePrimes)
    Finite.one_lt_card

theorem units_rank_rat : NumberField.Units.rank ℚ = 0 := by
  simp [NumberField.Units.rank]

/-- With the actual base-set cardinality, the rational T-unit square classes are
13-dimensional.  The cardinality is an explicit premise, not an asserted count. -/
theorem finrank_baseUnitSquare (hcard : BasePrimes.ncard = 12) :
    letI : Module (ZMod 2) (Additive
      (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
      Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
    Module.finrank (ZMod 2) (Additive
      (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) = 13 := by
  letI : Module (ZMod 2) (Additive
    (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
    Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
  have hS : BasePrimes.Finite := ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)
  letI : Finite (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes) :=
    Elkies28.NormUnitClass.finite_unitSquareClasses BasePrimes hS
  have hc := SelmerUnitClass.natCard_sUnit_quot_pow (K := ℚ) BasePrimes 2 hS
  have ht : Nat.card (Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ))
      (((2 : ℕ) : ℤ))) = 2 := by simpa using natCard_baseTorsion_two
  rw [finrank_sUnit_of_numberField ℚ BasePrimes hS, units_rank_rat, zero_add,
    hcard, ht] at hc
  have hc2 : Nat.card (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes) =
      2 ^ Module.finrank (ZMod 2) (Additive
        (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) := by
    calc
      Nat.card (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes) =
          Nat.card (Additive (Elkies28.NormUnitClass.UnitSquareClasses
            (F := ℚ) BasePrimes)) := Nat.card_congr Additive.ofMul
      _ = 2 ^ Module.finrank (ZMod 2) (Additive
          (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) := by
        simpa using Module.natCard_eq_pow_finrank (K := ZMod 2)
  apply Nat.pow_right_injective (a := 2) (by norm_num)
  dsimp only
  rw [← hc2, hc]
  norm_num [pow_succ]

/-- **The localized norm-image bound, modulo only the literal base-set count.**
The group and map are exactly those occurring in `NormUnitLocalized.lean`. -/
theorem thirteen_le_dimUnitNormRange (hcard : BasePrimes.ncard = 12) :
    13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes := by
  rw [← finrank_baseUnitSquare hcard]
  exact finrank_base_le_dimUnitNormRange

#print axioms Elkies28.ScalarNormImage.scalarSUnitMap
#print axioms Elkies28.ScalarNormImage.scalarSquareClassMap
#print axioms Elkies28.ScalarNormImage.finrank_factorField
#print axioms Elkies28.ScalarNormImage.unitNormClass_comp_scalarSquareClassMap
#print axioms Elkies28.ScalarNormImage.baseUnitToNormRange_injective
#print axioms Elkies28.ScalarNormImage.finrank_base_le_dimUnitNormRange
#print axioms Elkies28.ScalarNormImage.natCard_baseTorsion_two
#print axioms Elkies28.ScalarNormImage.finrank_baseUnitSquare
#print axioms Elkies28.ScalarNormImage.thirteen_le_dimUnitNormRange

end

end Elkies28.ScalarNormImage
