import BigPrimePrototype

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# Chunked residue certificates at the genuine big ramified prime
-/

open NumberField IsDedekindDomain

namespace Elkies28.BigFrobenius

noncomputable section

open New WithZero Elkies28 K28KummerWitnessData

/-- The genuine big-prime residue map, transported to `ZMod 20650099`. -/
noncomputable def bigResidueHom : 𝓞 K28Cubic.K →+* ZMod 20650099 :=
  bigResidueEquiv.symm.toRingHom.comp
    (algebraMap (𝓞 K28Cubic.K) (New.ResField BigPrimeKummer.w))

@[simp] theorem bigResidueHom_apply (x : 𝓞 K28Cubic.K) :
    bigResidueHom x = bigResidueEquiv.symm
      (algebraMap (𝓞 K28Cubic.K) (New.ResField BigPrimeKummer.w) x) := rfl

/-- Residue of `c1 * (a + (n+1) α)`, using `θ ↦ r` at the big prime. -/
def bigResidueFormula (a : ℤ) (n : ℕ) : ZMod 20650099 :=
  (((a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k -
    ((n : ℤ) + 1) * BigPrimeKummer.r : ℤ)) : ZMod 20650099)

/-- The genuine residue of the integral Kummer generator. -/
theorem bigResidueHom_theta :
    bigResidueHom Elkies28.K28PrimeThree.theta = BigPrimeKummer.r := by
  have hmem : Elkies28.K28PrimeThree.theta - (BigPrimeKummer.r : 𝓞 K28Cubic.K) ∈
      BigPrimeKummer.w.asIdeal := by
    rw [← BigPrimeKummer.aeval_Qr]
    exact BigPrimeKummer.qr_mem_w
  have hzero := (New.algebraMap_ResField_eq_zero).2 hmem
  have htheta : (algebraMap (𝓞 K28Cubic.K) (New.ResField BigPrimeKummer.w))
      Elkies28.K28PrimeThree.theta = (BigPrimeKummer.r : ℤ) := by
    rw [map_sub, map_intCast, sub_eq_zero] at hzero
    exact hzero
  rw [bigResidueHom_apply, htheta, map_intCast]

/-- Closed-form residue evaluation for every real relation factor. -/
theorem bigResidueHom_integralFactor (a : ℤ) (n : ℕ) :
    bigResidueHom (integralFactor a n) = bigResidueFormula a n := by
  have hO : integralFactor a n =
      (((a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k : ℤ)) : 𝓞 K28Cubic.K) -
      ((((n : ℤ) + 1 : ℤ)) : 𝓞 K28Cubic.K) * Elkies28.K28PrimeThree.theta := by
    apply NumberField.RingOfIntegers.ext
    rw [coe_integralFactor_value]
    have hsub :
        (((((((a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k : ℤ)) : 𝓞 K28Cubic.K) -
            ((((n : ℤ) + 1 : ℤ)) : 𝓞 K28Cubic.K) * Elkies28.K28PrimeThree.theta) :
              𝓞 K28Cubic.K) : K28Cubic.K)) =
          (((a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k : ℤ)) : K28Cubic.K) -
            (((((n : ℤ) + 1 : ℤ)) : K28Cubic.K)) *
              (Elkies28.K28PrimeThree.theta : K28Cubic.K) :=
      map_sub (algebraMap (𝓞 K28Cubic.K) K28Cubic.K) _ _
    rw [hsub]
    simp [Elkies28.K28PrimeThree.theta]
    left
    rfl
  rw [hO, map_sub, map_mul, map_intCast, map_intCast, bigResidueHom_theta]
  simp [bigResidueFormula]

/-- Residue of an arbitrary factor product, with no expansion in the proof. -/
theorem bigResidueHom_integralProduct (data : List (ℤ × ℕ)) :
    bigResidueHom (integralProduct data) =
      (data.map fun x => bigResidueFormula x.1 x.2).prod := by
  induction data with
  | nil => simp [integralProduct]
  | cons x xs ih =>
      simp only [integralProduct, List.map_cons, List.prod_cons, map_mul] at *
      rw [ih, bigResidueHom_integralFactor]

/-- Compact kernel certificate for the first genuine 256-factor chunk. -/
theorem chi110_chunk_000_bigResidue :
    bigResidueHom (integralProduct chi110_chunk_000) = 702868 := by
  rw [bigResidueHom_integralProduct]
  decide

#print axioms Elkies28.BigFrobenius.bigResidueHom_integralFactor
#print axioms Elkies28.BigFrobenius.bigResidueHom_integralProduct
#print axioms Elkies28.BigFrobenius.chi110_chunk_000_bigResidue

end
end Elkies28.BigFrobenius
