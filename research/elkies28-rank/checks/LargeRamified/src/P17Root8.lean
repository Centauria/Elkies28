import P17Prime
import P17HenselBridge
import K28OddUnitSquare
import K28KummerWitnessData

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module
open scoped nonZeroDivisors
namespace SeventeenCertificate.SimpleRoot8
open SeventeenCertificate.HenselBridge
open Elkies28.K28PrimeThree Elkies28.IntermediatePrimes
open Elkies28.LargeRamifiedFactorCover Elkies28.K28ActualKummerCharacter
open Elkies28.K28KummerWitnessData
open Elkies28.ValuationCompleteness.Delta17
noncomputable section

abbrev v : HeightOneSpectrum (𝓞 K28Cubic.K) := deltaPrime8

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

instance : v.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    Elkies28.IntermediatePrimes.not_seventeen_dvd_exponent_delta).symm
    ⟨Elkies28.ValuationCompleteness.Delta17.deltaQ8.map (Int.castRingHom (ZMod 17)), Elkies28.ValuationCompleteness.Delta17.deltaQ8_mem⟩
  change P.1.LiesOver _
  exact P.2.2

local instance : v.asIdeal.LiesOver (Ideal.span {((17 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}))


lemma ramification_one : v.asIdeal.ramificationIdx ℤ = 1 := by
  change deltaPrime8.asIdeal.ramificationIdx ℤ = 1
  exact deltaPrime8_ramification
lemma int_mem (a : ℤ) (ha : (17 : ℤ) ∣ a) :
    algebraMap ℤ (𝓞 K28Cubic.K) a ∈ v.asIdeal := by
  obtain ⟨c, rfl⟩ := ha
  rw [map_mul]
  have hp : algebraMap ℤ (𝓞 K28Cubic.K) (17 : ℤ) ∈ v.asIdeal :=
    (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(17 : ℤ)}) (17 : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  exact v.asIdeal.mul_mem_right _ hp

lemma delta_sub_eight_mem :
    Elkies28.IntermediatePrimes.delta - (8 : 𝓞 K28Cubic.K) ∈ v.asIdeal := by
  change _ ∈ deltaPrime8.asIdeal
  rw [ deltaPrime8_asIdeal]
  exact Ideal.subset_span (by simp)

lemma q_eval_arith (r : ℤ) :
    Elkies28.IntermediatePrimes.deltaPoly.eval r = r ^ 3 + Elkies28.IntermediatePrimes.deltaB * r ^ 2
      + Elkies28.IntermediatePrimes.deltaA * r + Elkies28.IntermediatePrimes.deltaC := by
  simp [deltaPoly, eval_add, eval_pow, eval_mul]

lemma q_derivative_eval_arith (r : ℤ) :
    Elkies28.IntermediatePrimes.deltaPoly.derivative.eval r =
      3 * r ^ 2 + 2 * Elkies28.IntermediatePrimes.deltaB * r + Elkies28.IntermediatePrimes.deltaA := by
  simp [deltaPoly, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_pow, eval_add, eval_mul, eval_pow]
  ring

lemma delta_eval_zero :
    aeval (Elkies28.IntermediatePrimes.delta : 𝓞 K28Cubic.K) Elkies28.IntermediatePrimes.deltaPoly = 0 :=
  by
    rw [← Elkies28.IntermediatePrimes.minpoly_delta]
    exact minpoly.aeval ℤ Elkies28.IntermediatePrimes.delta

lemma derivative_not_mem (r : ℤ) (hder : ¬ (17 : ℤ) ∣ Elkies28.IntermediatePrimes.deltaPoly.derivative.eval r) :
    aeval (algebraMap ℤ (𝓞 K28Cubic.K) r) Elkies28.IntermediatePrimes.deltaPoly.derivative ∉ v.asIdeal := by
  intro hmem
  apply hder
  have hm' : algebraMap ℤ (𝓞 K28Cubic.K) (Elkies28.IntermediatePrimes.deltaPoly.derivative.eval r) ∈ v.asIdeal := by
    simpa only [aeval_def, Polynomial.eval_map, Polynomial.eval₂_at_apply] using hmem
  have hd := int_pow_dvd_of_map_mem_pow v 17 (Elkies28.IntermediatePrimes.deltaPoly.derivative.eval r) 1 ramification_one
    (by simpa using hm')
  exact by simpa using hd

lemma eta_sub_mem_pow (r : ℤ) (depth : ℕ)
    (hder : ¬ (17 : ℤ) ∣ Elkies28.IntermediatePrimes.deltaPoly.derivative.eval r)
    (hsub : (17 : ℤ) ∣ r - 8)
    (hdvd : (17 : ℤ) ^ depth ∣ Elkies28.IntermediatePrimes.deltaPoly.eval r) :
    Elkies28.IntermediatePrimes.delta - algebraMap ℤ (𝓞 K28Cubic.K) r ∈ v.asIdeal ^ depth := by
  apply SeventeenCertificate.HenselBridge.sub_mem_pow_of_int_pow_dvd_eval_of_sub_dvd
    v 17 Elkies28.IntermediatePrimes.deltaPoly r 8 Elkies28.IntermediatePrimes.delta depth ramification_one _ delta_sub_eight_mem
      (derivative_not_mem r hder) hsub hdvd
  rw [← Elkies28.IntermediatePrimes.minpoly_delta]
  exact minpoly.aeval ℤ Elkies28.IntermediatePrimes.delta

/-- The certificate uses exactly the previously compiled real-small-place membership. -/
theorem v_mem_smallKPlaces : v ∈ smallKPlaces := deltaPrime8_mem_smallKPlaces

/-- Exact inverse power-basis coefficients: `D*theta = C + B*eta + eta^2`. -/
def basisDen : ℤ := Elkies28.ValuationCompleteness.Delta17.transportD
def basisB : ℤ := Elkies28.ValuationCompleteness.Delta17.transportC1
def basisC : ℤ := Elkies28.ValuationCompleteness.Delta17.transportC0

lemma theta_power_basis_identity_int :
    algebraMap ℤ (𝓞 K28Cubic.K) basisDen * theta =
      algebraMap ℤ (𝓞 K28Cubic.K) basisC +
        algebraMap ℤ (𝓞 K28Cubic.K) basisB * (Elkies28.IntermediatePrimes.delta : 𝓞 K28Cubic.K) + (Elkies28.IntermediatePrimes.delta : 𝓞 K28Cubic.K) ^ 2 := by
  apply RingOfIntegers.coe_injective (K := K28Cubic.K)
  change algebraMap ℤ K28Cubic.K basisDen *
      algebraMap (𝓞 K28Cubic.K) K28Cubic.K theta =
    algebraMap ℤ K28Cubic.K basisC +
      algebraMap ℤ K28Cubic.K basisB * (Elkies28.IntermediatePrimes.delta : K28Cubic.K) + (Elkies28.IntermediatePrimes.delta : K28Cubic.K) ^ 2
  simpa only [theta_coe, Elkies28.IntermediatePrimes.delta_coe, algebraMap_int_eq,
    eq_intCast, basisDen, basisC, basisB] using
      Elkies28.ValuationCompleteness.Delta17.delta_transport

lemma integralFactor_eq_linear (a : ℤ) (n : ℕ) :
    integralFactor a n =
      algebraMap ℤ (𝓞 K28Cubic.K) (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
        algebraMap ℤ (𝓞 K28Cubic.K) (-((n : ℤ) + 1)) * theta := by
  apply NumberField.RingOfIntegers.coe_injective
  change (integralFactor a n : K28Cubic.K) =
    (algebraMap (𝓞 K28Cubic.K) K28Cubic.K)
      (algebraMap ℤ (𝓞 K28Cubic.K) (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
        algebraMap ℤ (𝓞 K28Cubic.K) (-((n : ℤ) + 1)) * theta)
  rw [coe_integralFactor_value]
  simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K28Cubic.K) K28Cubic.K,
    algebraMap_int_eq, eq_intCast, map_intCast, theta_coe]
  push_cast
  ring

/-- Multiply one original integral factor by the common local unit `basisDen`. -/
def scaledFactor (a : ℤ) (n : ℕ) : 𝓞 K28Cubic.K :=
  algebraMap ℤ (𝓞 K28Cubic.K)
      (basisDen * (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k)) +
    algebraMap ℤ (𝓞 K28Cubic.K) (-((n : ℤ) + 1)) *
      (algebraMap ℤ (𝓞 K28Cubic.K) basisC +
        algebraMap ℤ (𝓞 K28Cubic.K) basisB * (Elkies28.IntermediatePrimes.delta : 𝓞 K28Cubic.K) + (Elkies28.IntermediatePrimes.delta : 𝓞 K28Cubic.K) ^ 2)

lemma scaledFactor_eq (a : ℤ) (n : ℕ) :
    scaledFactor a n = algebraMap ℤ (𝓞 K28Cubic.K) basisDen * integralFactor a n := by
  rw [integralFactor_eq_linear]
  simp only [scaledFactor]
  rw [← theta_power_basis_identity_int]
  simp only [map_add, map_sub, map_mul, map_natCast, map_ofNat]
  ring

def scaledIntegralProduct (data : List (ℤ × ℕ)) : 𝓞 K28Cubic.K :=
  (data.map (fun x => scaledFactor x.1 x.2)).prod

lemma scaledIntegralProduct_eq (data : List (ℤ × ℕ)) :
    scaledIntegralProduct data =
      (algebraMap ℤ (𝓞 K28Cubic.K) basisDen) ^ data.length * integralProduct data := by
  induction data with
  | nil => simp [scaledIntegralProduct, integralProduct]
  | cons x xs ih =>
      simp only [scaledIntegralProduct, integralProduct, List.map_cons, List.prod_cons,
        List.length_cons, scaledFactor_eq] at *
      rw [ih, pow_succ]
      ring

lemma two_not_mem : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal := by
  intro h
  have hd := int_pow_dvd_of_map_mem_pow v 17 2 1 ramification_one (by simpa using h)
  norm_num at hd


#print axioms derivative_not_mem
#print axioms scaledIntegralProduct_eq
end
end SeventeenCertificate.SimpleRoot8
