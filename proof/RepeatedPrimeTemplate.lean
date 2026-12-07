import BigPrimeAggregation
import K28LargeRamifiedDecompositions

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open NumberField IsDedekindDomain

namespace Elkies28.BigFrobenius

noncomputable section

open New WithZero Elkies28 K28KummerWitnessData
open Elkies28.K28PrimeThree Elkies28.ExponentDiscriminant
open Elkies28.RepeatedFibre Elkies28.LargeRamifiedDecompositions

variable (p : ℕ) [Fact p.Prime] (r : ℤ)
  (hA : Int.castRingHom (ZMod p) K28Cubic.cubA = -3 * (r : ZMod p) ^ 2)
  (hC : Int.castRingHom (ZMod p) K28Cubic.cubC = 2 * (r : ZMod p) ^ 3)
  (hexp : ¬ p ∣ RingOfIntegers.exponent theta)

local instance : Fintype (New.ResField (RepeatedFibre.w p r hA hC hexp)) :=
  Fintype.ofFinite _

/-- Every repeated-fibre ramified prime has residue field of cardinality `p`. -/
theorem card_resField_repeated (hr : (3 : ZMod p) * (r : ZMod p) ≠ 0) :
    Fintype.card (New.ResField (RepeatedFibre.w p r hA hC hexp)) = p := by
  letI : (RepeatedFibre.w p r hA hC hexp).asIdeal.LiesOver
      (Ideal.span {(p : ℤ)}) :=
    (RepeatedFibre.ramifiedPrime p r hA hC hexp).2.2
  rw [← Nat.card_eq_fintype_card, New.card_ResField]
  have h := Ideal.pow_inertiaDeg p (RepeatedFibre.w p r hA hC hexp).asIdeal
  rw [RepeatedFibre.w_inertia p r hA hC hexp hr] at h
  simpa using h.symm

/-- Canonical prime-field model of a repeated-fibre residue field. -/
noncomputable def repeatedResidueEquiv (hr : (3 : ZMod p) * (r : ZMod p) ≠ 0) :
    ZMod p ≃+* New.ResField (RepeatedFibre.w p r hA hC hexp) :=
  ZMod.ringEquivOfPrime _ (Fact.out) (card_resField_repeated p r hA hC hexp hr)

noncomputable def repeatedResidueHom (hr : (3 : ZMod p) * (r : ZMod p) ≠ 0) :
    𝓞 K28Cubic.K →+* ZMod p :=
  (repeatedResidueEquiv p r hA hC hexp hr).symm.toRingHom.comp
    (algebraMap (𝓞 K28Cubic.K)
      (New.ResField (RepeatedFibre.w p r hA hC hexp)))

lemma repeatedResidueHom_apply (hr : (3 : ZMod p) * (r : ZMod p) ≠ 0)
    (x : 𝓞 K28Cubic.K) :
    repeatedResidueHom p r hA hC hexp hr x =
      (repeatedResidueEquiv p r hA hC hexp hr).symm
        (algebraMap (𝓞 K28Cubic.K)
          (New.ResField (RepeatedFibre.w p r hA hC hexp)) x) := rfl

lemma repeated_aeval_Qr :
    Polynomial.aeval theta (RepeatedFibre.Qr r) = theta - (r : 𝓞 K28Cubic.K) := by
  simp [RepeatedFibre.Qr]

lemma repeated_qr_mem_w :
    Polynomial.aeval theta (RepeatedFibre.Qr r) ∈ (RepeatedFibre.w p r hA hC hexp).asIdeal := by
  rw [RepeatedFibre.w_eq_span]
  exact Ideal.subset_span (by simp)

lemma repeatedResidueHom_theta (hr : (3 : ZMod p) * (r : ZMod p) ≠ 0) :
    repeatedResidueHom p r hA hC hexp hr theta = (r : ZMod p) := by
  rw [repeatedResidueHom_apply]
  have hmem : theta - (r : 𝓞 K28Cubic.K) ∈
      (RepeatedFibre.w p r hA hC hexp).asIdeal := by
    rw [← repeated_aeval_Qr]
    exact repeated_qr_mem_w p r hA hC hexp
  have hzero := (New.algebraMap_ResField_eq_zero).2 hmem
  have htheta : algebraMap (𝓞 K28Cubic.K)
      (New.ResField (RepeatedFibre.w p r hA hC hexp)) theta =
        (r : New.ResField (RepeatedFibre.w p r hA hC hexp)) := by
    rw [map_sub, map_intCast, sub_eq_zero] at hzero
    exact hzero
  rw [htheta, map_intCast]

def repeatedResidueFormula (a : ℤ) (n : ℕ) : ZMod p :=
  ((a * K28Cubic.c1 - (n + 1) * K28Cubic.k - (n + 1) * r : ℤ) : ZMod p)

lemma repeatedResidueHom_integralFactor
    (hr : (3 : ZMod p) * (r : ZMod p) ≠ 0) (a : ℤ) (n : ℕ) :
    repeatedResidueHom p r hA hC hexp hr (integralFactor a n) =
      repeatedResidueFormula p r a n := by
  have hO : integralFactor a n =
      (((a * K28Cubic.c1 - (n + 1) * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
        (n + 1) • theta := by
    apply NumberField.RingOfIntegers.ext
    rw [coe_integralFactor_value]
    have hsub :
        ((((((a * K28Cubic.c1 - (n + 1) * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
            (n + 1) • theta) : 𝓞 K28Cubic.K) : K28Cubic.K) =
          (((a * K28Cubic.c1 - (n + 1) * K28Cubic.k : ℤ) : K28Cubic.K)) -
            (n + 1) • (theta : K28Cubic.K) :=
      map_sub (algebraMap (𝓞 K28Cubic.K) K28Cubic.K) _ _
    rw [hsub]
    simp [K28PrimeThree.theta]
    left
    rfl
  rw [hO, map_sub, map_nsmul, repeatedResidueHom_theta]
  simp [repeatedResidueFormula, map_mul, map_add, map_intCast]

lemma integralProduct_cons (x : ℤ × ℕ) (rest : List (ℤ × ℕ)) :
    integralProduct (x :: rest) = integralFactor x.1 x.2 * integralProduct rest := by
  simp [integralProduct]

lemma repeatedResidueHom_integralProduct
    (hr : (3 : ZMod p) * (r : ZMod p) ≠ 0) (data : List (ℤ × ℕ)) :
    repeatedResidueHom p r hA hC hexp hr (integralProduct data) =
      (data.map fun x => repeatedResidueFormula p r x.1 x.2).prod := by
  induction data with
  | nil => simp [integralProduct]
  | cons x rest ih =>
      rw [integralProduct_cons, map_mul,
        repeatedResidueHom_integralFactor, ih, List.map_cons, List.prod_cons]

end

section ConcretePrimes

local instance : Fact (Nat.Prime ElkiesBK.P1) := ⟨Elkies28.Pratt.prime_P1⟩
local instance : Fact (Nat.Prime ElkiesBK.P2) := ⟨Elkies28.Pratt.prime_P2⟩

noncomputable def p1ResidueEquiv : ZMod ElkiesBK.P1 ≃+*
    New.ResField Elkies28.LargeRamifiedDecompositions.P1.w :=
  repeatedResidueEquiv ElkiesBK.P1 Elkies28.LargeRamifiedDecompositions.P1.r
    Elkies28.LargeRamifiedDecompositions.P1.hA Elkies28.LargeRamifiedDecompositions.P1.hC
    Elkies28.K28RepeatedRoots.BigP1.not_dvd_exponent Elkies28.LargeRamifiedDecompositions.P1.hr

noncomputable def p1ResidueHom : 𝓞 K28Cubic.K →+* ZMod ElkiesBK.P1 :=
  repeatedResidueHom ElkiesBK.P1 Elkies28.LargeRamifiedDecompositions.P1.r
    Elkies28.LargeRamifiedDecompositions.P1.hA Elkies28.LargeRamifiedDecompositions.P1.hC
    Elkies28.K28RepeatedRoots.BigP1.not_dvd_exponent Elkies28.LargeRamifiedDecompositions.P1.hr

lemma p1_w_isPrimeOver : Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal ∈
    (Ideal.span {(ElkiesBK.P1 : ℤ)}).primesOver (𝓞 K28Cubic.K) := by
  unfold Elkies28.LargeRamifiedDecompositions.P1.w
  exact (Elkies28.RepeatedFibre.ramifiedPrime ElkiesBK.P1
    Elkies28.LargeRamifiedDecompositions.P1.r
    Elkies28.LargeRamifiedDecompositions.P1.hA
    Elkies28.LargeRamifiedDecompositions.P1.hC
    Elkies28.K28RepeatedRoots.BigP1.not_dvd_exponent).2

lemma p1ResidueHom_apply (x : 𝓞 K28Cubic.K) :
    p1ResidueHom x = p1ResidueEquiv.symm
      (algebraMap (𝓞 K28Cubic.K) (New.ResField Elkies28.LargeRamifiedDecompositions.P1.w) x) := rfl

noncomputable def p2ResidueEquiv : ZMod ElkiesBK.P2 ≃+*
    New.ResField Elkies28.LargeRamifiedDecompositions.P2.w :=
  repeatedResidueEquiv ElkiesBK.P2 Elkies28.LargeRamifiedDecompositions.P2.r
    Elkies28.LargeRamifiedDecompositions.P2.hA Elkies28.LargeRamifiedDecompositions.P2.hC
    Elkies28.K28RepeatedRoots.BigP2.not_dvd_exponent Elkies28.LargeRamifiedDecompositions.P2.hr

noncomputable def p2ResidueHom : 𝓞 K28Cubic.K →+* ZMod ElkiesBK.P2 :=
  repeatedResidueHom ElkiesBK.P2 Elkies28.LargeRamifiedDecompositions.P2.r
    Elkies28.LargeRamifiedDecompositions.P2.hA Elkies28.LargeRamifiedDecompositions.P2.hC
    Elkies28.K28RepeatedRoots.BigP2.not_dvd_exponent Elkies28.LargeRamifiedDecompositions.P2.hr

lemma p2_w_isPrimeOver : Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal ∈
    (Ideal.span {(ElkiesBK.P2 : ℤ)}).primesOver (𝓞 K28Cubic.K) := by
  unfold Elkies28.LargeRamifiedDecompositions.P2.w
  exact (Elkies28.RepeatedFibre.ramifiedPrime ElkiesBK.P2
    Elkies28.LargeRamifiedDecompositions.P2.r
    Elkies28.LargeRamifiedDecompositions.P2.hA
    Elkies28.LargeRamifiedDecompositions.P2.hC
    Elkies28.K28RepeatedRoots.BigP2.not_dvd_exponent).2

lemma p2ResidueHom_apply (x : 𝓞 K28Cubic.K) :
    p2ResidueHom x = p2ResidueEquiv.symm
      (algebraMap (𝓞 K28Cubic.K) (New.ResField Elkies28.LargeRamifiedDecompositions.P2.w) x) := rfl

end ConcretePrimes

end Elkies28.BigFrobenius