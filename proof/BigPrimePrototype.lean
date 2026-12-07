import NumericPrototype

open NumberField IsDedekindDomain

namespace Elkies28.BigFrobenius

noncomputable section

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

open Elkies28 BigPrimeKummer K28KummerWitnessData

local instance : Fact (Nat.Prime 20650099) := ⟨by norm_num⟩

local instance : Fintype (New.ResField BigPrimeKummer.w) := Fintype.ofFinite _

/-- The genuine ramified place has prime residue field of cardinality 20650099. -/
theorem card_resField_big :
    Fintype.card (New.ResField BigPrimeKummer.w) = 20650099 := by
  letI : BigPrimeKummer.w.asIdeal.LiesOver
      (Ideal.span {(20650099 : ℤ)}) := BigPrimeKummer.w_liesOver
  rw [← Nat.card_eq_fintype_card, New.card_ResField]
  have h := Ideal.pow_inertiaDeg 20650099 BigPrimeKummer.w.asIdeal
  rw [BigPrimeKummer.w_inertia] at h
  simpa using h.symm

/-- The canonical prime-field equivalence at the genuine ramified place. -/
noncomputable def bigResidueEquiv : ZMod 20650099 ≃+* New.ResField BigPrimeKummer.w :=
  ZMod.ringEquivOfPrime (New.ResField BigPrimeKummer.w) (by norm_num) card_resField_big

/-- The chosen Kummer integral factor, transported to the prime field, is 15669830. -/
theorem residue_equiv_integralFactor_prototype :
    bigResidueEquiv.symm (algebraMap (𝓞 K28Cubic.K) (New.ResField BigPrimeKummer.w)
      (integralFactor (-14789589492236) 0)) = (15669830 : ZMod 20650099) := by
  have hmem : Elkies28.K28PrimeThree.theta - (BigPrimeKummer.r : 𝓞 K28Cubic.K) ∈
      BigPrimeKummer.w.asIdeal := by
    rw [← BigPrimeKummer.aeval_Qr]
    exact BigPrimeKummer.qr_mem_w
  have hzero := (New.algebraMap_ResField_eq_zero).2 hmem
  have htheta : algebraMap (𝓞 K28Cubic.K) (New.ResField BigPrimeKummer.w)
      Elkies28.K28PrimeThree.theta = (BigPrimeKummer.r : New.ResField BigPrimeKummer.w) := by
    rw [map_sub, map_intCast, sub_eq_zero] at hzero
    exact hzero
  have hthetaZ : bigResidueEquiv.symm
      (algebraMap (𝓞 K28Cubic.K) (New.ResField BigPrimeKummer.w)
        Elkies28.K28PrimeThree.theta) = (BigPrimeKummer.r : ZMod 20650099) := by
    rw [htheta, map_intCast]
  have hO : integralFactor (-14789589492236) 0 =
      ((((-14789589492236 : ℤ) * K28Cubic.c1 - K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
        Elkies28.K28PrimeThree.theta := by
    apply NumberField.RingOfIntegers.ext
    rw [coe_integralFactor_value]
    have hsub :
        ((((((-14789589492236 * K28Cubic.c1 - K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
            Elkies28.K28PrimeThree.theta) : 𝓞 K28Cubic.K) : K28Cubic.K) =
          ((((-14789589492236 * K28Cubic.c1 - K28Cubic.k : ℤ) : K28Cubic.K)) -
            (Elkies28.K28PrimeThree.theta : K28Cubic.K)) :=
      map_sub (algebraMap (𝓞 K28Cubic.K) K28Cubic.K) _ _
    rw [hsub]
    simp [Elkies28.K28PrimeThree.theta]
    rfl
  rw [hO]
  simp only [map_sub, map_intCast, hthetaZ]
  norm_num [BigPrimeKummer.r, K28Cubic.c1, K28Cubic.k]
  decide

/-- The selected genuine `χ110` integral factor has nonsquare residue at the
real big ramified prime. -/
theorem not_isSquare_residue_integralFactor_prototype :
    ¬ IsSquare (algebraMap (𝓞 K28Cubic.K) (New.ResField BigPrimeKummer.w)
      (integralFactor (-14789589492236) 0)) := by
  intro hs
  have him := hs.map bigResidueEquiv.symm.toMonoidHom
  change IsSquare (bigResidueEquiv.symm
    (algebraMap (𝓞 K28Cubic.K) (New.ResField BigPrimeKummer.w)
      (integralFactor (-14789589492236) 0))) at him
  rw [residue_equiv_integralFactor_prototype] at him
  exact big_nonsquare_15669830 him

/-- Consequently its image in the actual completion is nonsquare. -/
theorem not_isSquare_completion_integralFactor_prototype :
    ¬ IsSquare (algebraMap K28Cubic.K (New.LocField BigPrimeKummer.w)
      ((integralFactor (-14789589492236) 0 : 𝓞 K28Cubic.K) : K28Cubic.K)) :=
  not_isSquare_algebraMap_of_not_isSquare_residue _ _
    not_isSquare_residue_integralFactor_prototype

/-- The real big place is odd, certified by its lying-over datum. -/
theorem two_notMem_big : (2 : 𝓞 K28Cubic.K) ∉ BigPrimeKummer.w.asIdeal := by
  intro hmem
  letI : BigPrimeKummer.w.asIdeal.LiesOver
      (Ideal.span {(20650099 : ℤ)}) := BigPrimeKummer.w_liesOver
  have hu : (2 : ℤ) ∈ Ideal.under ℤ BigPrimeKummer.w.asIdeal :=
    (Ideal.mem_under ℤ BigPrimeKummer.w.asIdeal).2 (by simpa using hmem)
  rw [← Ideal.LiesOver.over
      (p := Ideal.span {(20650099 : ℤ)}) (P := BigPrimeKummer.w.asIdeal),
    Ideal.mem_span_singleton] at hu
  norm_num at hu

/-- The selected factor is a unit at the big place, as its residue is nonzero. -/
theorem integralFactor_prototype_notMem_big :
    integralFactor (-14789589492236) 0 ∉ BigPrimeKummer.w.asIdeal := by
  intro hmem
  have hz := (New.algebraMap_ResField_eq_zero).2 hmem
  have he := residue_equiv_integralFactor_prototype
  rw [hz, map_zero] at he
  have hc : (0 : ZMod 20650099) = 15669830 := he
  exact (by decide : (0 : ZMod 20650099) ≠ 15669830) hc

/-- Its valuation at the genuine ramified prime is exactly zero (valuation
normalization `1`, logarithm `0`). -/
theorem valuation_integralFactor_prototype_big :
    BigPrimeKummer.w.valuation K28Cubic.K
      ((integralFactor (-14789589492236) 0 : 𝓞 K28Cubic.K) : K28Cubic.K) = 1 := by
  rw [← New.v_algebraMap_eq_valuation]
  exact New.v_algebraMap_eq_one integralFactor_prototype_notMem_big

/-- The Kummer generator represented by this single genuine factor. -/
noncomputable def integralFactorPrototypeUnit : K28Cubic.Kˣ :=
  Units.mk0 ((integralFactor (-14789589492236) 0 : 𝓞 K28Cubic.K) : K28Cubic.K) (by
    intro h
    apply integralFactor_ne_zero (-14789589492236) 0
    apply NumberField.RingOfIntegers.ext
    simpa using h)

/-- Actual Frobenius/uniformizer Hilbert-symbol evaluation: the selected real
factor has nontrivial quadratic local character at `BigPrimeKummer.w`. -/
theorem hilbertSymbol_integralFactor_prototype_big_ne_one :
    New.hilbertSymbol BigPrimeKummer.w integralFactorPrototypeUnit
      (New.uniformizer BigPrimeKummer.w) ≠ 1 := by
  apply hilbertSymbol_uniformizer_ne_one_of_not_isSquare_residue
    BigPrimeKummer.w integralFactorPrototypeUnit
    (integralFactor (-14789589492236) 0) rfl two_notMem_big
    ?_ not_isSquare_residue_integralFactor_prototype
  rw [show integralFactorPrototypeUnit.val =
    ((integralFactor (-14789589492236) 0 : 𝓞 K28Cubic.K) : K28Cubic.K) from rfl,
    valuation_integralFactor_prototype_big]
  simp

#print axioms Elkies28.BigFrobenius.two_notMem_big
#print axioms Elkies28.BigFrobenius.integralFactor_prototype_notMem_big
#print axioms Elkies28.BigFrobenius.valuation_integralFactor_prototype_big
#print axioms Elkies28.BigFrobenius.hilbertSymbol_integralFactor_prototype_big_ne_one


#print axioms Elkies28.BigFrobenius.not_isSquare_completion_integralFactor_prototype

#print axioms Elkies28.BigFrobenius.card_resField_big
#print axioms Elkies28.BigFrobenius.bigResidueEquiv
#print axioms Elkies28.BigFrobenius.residue_equiv_integralFactor_prototype

end

end Elkies28.BigFrobenius
