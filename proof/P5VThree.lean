import PrimeFiveSmallKPlaces
import K28OddUnitSquare
import K28KummerWitnessData
import K28HenselBridge

/-!
Local-square infrastructure at the genuine prime `PrimeFive.vThree` above 5.
The repaired integral generator is `eta`; its residue at this prime is 2.
No repeated-root model for `theta` and no character/dimension hypothesis is used.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module
open scoped nonZeroDivisors

namespace Elkies28.FiveRepair.VThree

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28PrimeFive
open Elkies28.K28SmallRamifiedScout Elkies28.K28SmallRamifiedScout.PrimeFive
open Elkies28.LargeRamifiedFactorCover Elkies28.K28ActualKummerCharacter
open Elkies28.K28KummerWitnessData Elkies28.K28HenselBridge

abbrev v : HeightOneSpectrum (𝓞 K28Cubic.K) := vThree

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

instance : v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)}) := by
  change primeThree.1.LiesOver _
  exact primeThree.2.2

local instance : v.asIdeal.LiesOver (Ideal.span {((5 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)}))

lemma root_two : (q.map (Int.castRingHom (ZMod 5))).IsRoot (2 : ZMod 5) := by
  rw [q_map_five]
  simp [fiveFactors, IsRoot]
  decide

lemma int_mem (a : ℤ) (ha : (5 : ℤ) ∣ a) :
    algebraMap ℤ (𝓞 K28Cubic.K) a ∈ v.asIdeal := by
  obtain ⟨c, rfl⟩ := ha
  rw [map_mul]
  have hp : algebraMap ℤ (𝓞 K28Cubic.K) (5 : ℤ) ∈ v.asIdeal :=
    (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(5 : ℤ)}) (5 : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  exact v.asIdeal.mul_mem_right _ hp

lemma eta_sub_two_mem :
    K28PrimeFive.eta - algebraMap ℤ (𝓞 K28Cubic.K) 2 ∈ v.asIdeal := by
  have heq : K28PrimeFive.eta - algebraMap ℤ (𝓞 K28Cubic.K) 2 =
      aeval K28PrimeFive.eta Qthree - (5 : 𝓞 K28Cubic.K) := by
    norm_num [Qthree, aeval_def]
    ring
  rw [vThree_eq_span, heq]
  exact Ideal.sub_mem _
    (Ideal.subset_span (by simp))
    (Ideal.subset_span (by simp))

lemma q_eval_arith (r : ℤ) :
    q.eval r = r ^ 3 + qA * r ^ 2 + qB * r + qC := by
  simp [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul]

lemma q_derivative_eval_arith (r : ℤ) :
    q.derivative.eval r = 3 * r ^ 2 + 2 * qA * r + qB := by
  simp [q, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow]
  ring

/-- The selected genuine prime has ramification index one because `X+C 3` is a
simple normalized factor of the eta minimal polynomial modulo 5. -/
lemma v_ramification : v.asIdeal.ramificationIdx ℤ = 1 := by
  change ((((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod not_five_dvd_exponent_eta).symm
    ⟨Qthree.map (Int.castRingHom (ZMod 5)), Qthree_mem⟩).1 : Ideal (𝓞 K28Cubic.K))).ramificationIdx ℤ = 1
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_five_dvd_exponent_eta Qthree_mem, minpoly_eta]
  have hzero : q.map (Int.castRingHom (ZMod 5)) ≠ 0 :=
    (q_monic.map (Int.castRingHom (ZMod 5))).ne_zero
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors
      (q.map (Int.castRingHom (ZMod 5)))).Nodup := by
    rw [normalizedFactors_q_map_five]
    have h23 : (X + C 2 : (ZMod 5)[X]) ≠ X + C 3 := by
      intro h
      have h' := congrArg (Polynomial.eval 0) h
      norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
      exact (by decide : (2 : ZMod 5) ≠ 3) h'
    have h24 : (X + C 2 : (ZMod 5)[X]) ≠ X + C 4 := by
      intro h
      have h' := congrArg (Polynomial.eval 0) h
      norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
      exact (by decide : (2 : ZMod 5) ≠ 4) h'
    have h34 : (X + C 3 : (ZMod 5)[X]) ≠ X + C 4 := by
      intro h
      have h' := congrArg (Polynomial.eval 0) h
      norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
      exact (by decide : (3 : ZMod 5) ≠ 4) h'
    unfold fiveFactors
    refine Multiset.nodup_cons.mpr ⟨?_, Multiset.nodup_cons.mpr ⟨?_, ?_⟩⟩
    · simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using
        (not_or_intro h23 h24)
    · simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using h34
    · simp
  have hlin : (X + C (3 : ZMod 5)) = X - C (2 : ZMod 5) := by
    rw [sub_eq_add_neg, ← C_neg]
    congr 1
  rw [Qthree_map, hlin, multiplicity_eq_count_normalizedFactors
    (Polynomial.irreducible_X_sub_C (2 : ZMod 5)),
    (Polynomial.monic_X_sub_C (2 : ZMod 5)).normalize_eq_self]
  apply Multiset.count_eq_one_of_mem hnodup
  rw [Polynomial.mem_normalizedFactors_iff hzero]
  exact ⟨Polynomial.irreducible_X_sub_C _, Polynomial.monic_X_sub_C _,
    Polynomial.dvd_iff_isRoot.mpr root_two⟩

lemma derivative_not_mem (r : ℤ) (hder : ¬ (5 : ℤ) ∣ q.derivative.eval r) :
    aeval (algebraMap ℤ (𝓞 K28Cubic.K) r) q.derivative ∉ v.asIdeal := by
  intro hmem
  apply hder
  have hm' : algebraMap ℤ (𝓞 K28Cubic.K) (q.derivative.eval r) ∈ v.asIdeal := by
    simpa only [aeval_def, Polynomial.eval_map, Polynomial.eval₂_at_apply] using hmem
  have hd := int_pow_dvd_of_map_mem_pow v 5 (q.derivative.eval r) 1 v_ramification
    (by simpa using hm')
  exact by simpa using hd

lemma eta_sub_mem_pow (r : ℤ) (depth : ℕ)
    (hder : ¬ (5 : ℤ) ∣ q.derivative.eval r)
    (hsub : (5 : ℤ) ∣ r - 2)
    (hdvd : (5 : ℤ) ^ depth ∣ q.eval r) :
    K28PrimeFive.eta - algebraMap ℤ (𝓞 K28Cubic.K) r ∈ v.asIdeal ^ depth := by
  apply K28HenselBridge.sub_mem_pow_of_int_pow_dvd_eval_of_sub_dvd
    v 5 q r 2 K28PrimeFive.eta depth v_ramification _ eta_sub_two_mem
      (derivative_not_mem r hder) hsub hdvd
  rw [← minpoly_eta]
  exact minpoly.aeval ℤ K28PrimeFive.eta

/-- The certificate uses exactly the previously compiled real-small-place membership. -/
theorem v_mem_smallKPlaces : v ∈ smallKPlaces := vThree_mem_smallKPlaces

/-- Exact inverse power-basis coefficients: `D*theta = C + B*eta + eta^2`. -/
def basisDen : ℤ := 5230988218979450344035818867738487706759578760811828636017440945759885024494436
def basisC : ℤ := -10461976437958900688071637735476975413519157521623657272034881891519770048988872
def basisB : ℤ := -285408176577074155876027850088370385791007719995434048

lemma basisDen_sub_one_mem :
    algebraMap ℤ (𝓞 K28Cubic.K) basisDen - 1 ∈ v.asIdeal := by
  have h : (5 : ℤ) ∣ basisDen - 1 := by norm_num [basisDen]
  simpa using int_mem (basisDen - 1) h

lemma theta_power_basis_identity :
    (basisDen : K28Cubic.K) * (AdjoinRoot.root K28Cubic.hQ) =
      (basisC : K28Cubic.K) + (basisB : K28Cubic.K) * xi + xi ^ 2 := by
  have hr := K28PrimeThree.root_cubic
  simp only [K28Cubic.cubA, K28Cubic.cubC] at hr
  simp only [basisDen, basisC, basisB, xi]
  field_simp
  linear_combination (-2 - AdjoinRoot.root K28Cubic.hQ) * hr

lemma theta_power_basis_identity_int :
    algebraMap ℤ (𝓞 K28Cubic.K) basisDen * theta =
      algebraMap ℤ (𝓞 K28Cubic.K) basisC +
        algebraMap ℤ (𝓞 K28Cubic.K) basisB * K28PrimeFive.eta + K28PrimeFive.eta ^ 2 := by
  apply RingOfIntegers.coe_injective (K := K28Cubic.K)
  change algebraMap ℤ K28Cubic.K basisDen *
      algebraMap (𝓞 K28Cubic.K) K28Cubic.K theta =
    algebraMap ℤ K28Cubic.K basisC +
      algebraMap ℤ K28Cubic.K basisB * xi + xi ^ 2
  simpa only [K28PrimeThree.theta_coe, eta_coe, algebraMap_int_eq, eq_intCast] using
    theta_power_basis_identity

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
    algebraMap_int_eq, eq_intCast, map_intCast, K28PrimeThree.theta_coe]
  push_cast
  ring

/-- Multiply one original integral factor by the common local unit `basisDen`. -/
def scaledFactor (a : ℤ) (n : ℕ) : 𝓞 K28Cubic.K :=
  algebraMap ℤ (𝓞 K28Cubic.K)
      (basisDen * (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k)) +
    algebraMap ℤ (𝓞 K28Cubic.K) (-((n : ℤ) + 1)) *
      (algebraMap ℤ (𝓞 K28Cubic.K) basisC +
        algebraMap ℤ (𝓞 K28Cubic.K) basisB * K28PrimeFive.eta + K28PrimeFive.eta ^ 2)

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
  have hd := int_pow_dvd_of_map_mem_pow v 5 2 1 v_ramification (by simpa using h)
  norm_num at hd

lemma basisDen_isSquare :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (algebraMap ℤ (𝓞 K28Cubic.K) basisDen))) := by
  apply isSquare_of_odd_residue_square v two_not_mem
    (algebraMap ℤ (𝓞 K28Cubic.K) basisDen) 1 1
  · simpa only [mul_one, sub_self] using (Ideal.zero_mem v.asIdeal)
  · simpa using basisDen_sub_one_mem

#print axioms v_ramification
#print axioms v_mem_smallKPlaces
#print axioms basisDen_isSquare

end

end Elkies28.FiveRepair.VThree
