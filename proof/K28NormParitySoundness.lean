import K28NormParityPrime
import K28AbsNormCount

/-! Relate the finite arithmetic parity stream to every actual K28 prime
outside the rational small support, including the three large bad fibres. -/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors Classical

namespace Elkies28.K28NormParity

open K28PrimeThree K28KummerWitnessData K28LinearFactorNorm K28AbsNormCount

noncomputable section

private abbrev K := K28Cubic.K

private theorem under_eq_span_below (v : HeightOneSpectrum O) :
    v.asIdeal.under ℤ = Ideal.span {(below v : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

private theorem below_eq_of_under_eq (v : HeightOneSpectrum O) (p : ℕ)
    (h : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)}) : below v = p := by
  change (v.asIdeal.under ℤ).absNorm = p
  rw [h, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

private theorem scalar_not_dvd (p : ℕ) [Fact p.Prime] (hp : ¬p ∣ smallBase)
    (d : ℤ × ℕ) (hn : d.2 ≤ 4) : ¬(p : ℤ) ∣ scalar d := by
  intro hd
  have hcast : scalar d = ((d.2 + 1 : ℕ) : ℤ) := by simp [scalar]
  rw [hcast] at hd
  have hd' : p ∣ d.2 + 1 := by exact_mod_cast hd
  have hpow : d.2 + 1 ∣ smallBase ^ 2 := by
    obtain ⟨a, n⟩ := d
    change n ≤ 4 at hn
    change n + 1 ∣ smallBase ^ 2
    interval_cases n <;> decide
  exact hp ((Fact.out : p.Prime).dvd_of_dvd_pow (hd'.trans hpow))

private theorem literal_factor (d : ℤ × ℕ) :
    integralFactor d.1 d.2 = (coefficient d : O) - (scalar d : O) * theta :=
  integralFactor_eq_sub_mul d.1 d.2

private theorem large_fibre_not_dvd (p : ℕ) [Fact p.Prime] (r : Row)
    (ok : rowTest r = true) (hl : p ∣ largeBase) : ¬p ∣ rowNorm r.data := by
  intro h
  have hg := Nat.dvd_gcd h hl
  rw [(rowTest_spec ok).1.2.2.2.1.gcd_eq_one] at hg
  exact (Fact.out : p.Prime).not_dvd_one hg

private theorem count_factor_of_rowTest (v : HeightOneSpectrum O) (p : ℕ) [Fact p.Prime]
    (hv : below v = p) (hp : ¬p ∣ smallBase) (r : Row) (ok : rowTest r = true) :
    FractionalIdeal.count K v
        (FractionalIdeal.spanSingleton O⁰ (algebraMap O K (integralFactor r.data.1 r.data.2))) =
      if integralFactor r.data.1 r.data.2 ∈ v.asIdeal then (multiplicity p (rowNorm r.data) : ℤ)
      else 0 := by
  classical
  by_cases hl : p ∣ largeBase
  · have hnd := large_fibre_not_dvd p r ok hl
    have hnorm : ¬ p ∣ (Ideal.span {integralFactor r.data.1 r.data.2}).absNorm := by
      rw [absNorm_span_integralFactor]
      exact hnd
    have hunder := under_eq_span_below v
    rw [hv] at hunder
    rw [count_spanSingleton_algebraMap_eq_zero_of_not_dvd_absNorm v p hunder hnorm,
      multiplicity_eq_zero_of_not_dvd hnd]
    simp
  by_cases hm : integralFactor r.data.1 r.data.2 ∈ v.asIdeal
  · rw [if_pos hm]
    have hexp := not_dvd_exponent_of_ordinary p Fact.out hp hl
    have hb := scalar_not_dvd p hp r.data (rowTest_spec ok).1.2.2.2.2
    obtain ⟨hnorm, hunique⟩ := norm_and_unique_of_linear_mem p hexp v hv
      (coefficient r.data) (scalar r.data) hb (literal_factor r.data ▸ hm)
    rw [count_spanSingleton_algebraMap_eq_multiplicity_absNorm_of_unique v p
          (integralFactor_ne_zero _ _) hnorm
          (fun w hw hmw => hunique w (below_eq_of_under_eq w p hw) (literal_factor r.data ▸ hmw)),
      absNorm_span_integralFactor]
    rfl
  · rw [if_neg hm]
    exact count_spanSingleton_algebraMap_eq_zero_of_notMem v hm

/-- The additive parity contributed by one actual integral relation factor. -/
def factorWeight (v : HeightOneSpectrum O) (d : ℤ × ℕ) : ZMod 2 :=
  ((-(v.intValuation (integralFactor d.1 d.2)).log : ℤ) : ZMod 2)

private theorem count_factor_eq_neg_log (v : HeightOneSpectrum O) (d : ℤ × ℕ) :
    FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton O⁰ (algebraMap O K (integralFactor d.1 d.2))) =
      -(v.intValuation (integralFactor d.1 d.2)).log := by
  rw [← FractionalIdeal.coeIdeal_span_singleton, count_coeIdeal_eq_multiplicity v,
    v.intValuation_eq_exp_neg_multiplicity (integralFactor_ne_zero _ _), WithZero.log_exp, neg_neg]
  simpa [Ideal.zero_eq_bot] using integralFactor_ne_zero d.1 d.2

private theorem factorWeight_eq_of_rowTest (v : HeightOneSpectrum O) (p : ℕ) [Fact p.Prime]
    (hv : below v = p) (hp : ¬p ∣ smallBase) (r : Row) (ok : rowTest r = true) :
    factorWeight v r.data = if integralFactor r.data.1 r.data.2 ∈ v.asIdeal then
      (multiplicity p (rowNorm r.data) : ZMod 2) else 0 := by
  classical
  have h := count_factor_of_rowTest v p hv hp r ok
  rw [count_factor_eq_neg_log] at h
  unfold factorWeight
  by_cases hx : integralFactor r.data.1 r.data.2 ∈ v.asIdeal
  · simp only [ite_eq_left hx] at h ⊢
    exact_mod_cast congrArg (fun x : ℤ => (x : ZMod 2)) h
  · simp only [ite_eq_right hx] at h ⊢
    simpa using congrArg (fun x : ℤ => (x : ZMod 2)) h

/-- On every true prime away from the small rational support, evaluation of a
checked parity stream gives the mod-two valuation of the actual factor list. -/
theorem rowKeys_sound_at_prime (v : HeightOneSpectrum O) (rs : List Row) (ok : rs.all rowTest = true)
    (hp : ¬ below v ∣ smallBase) :
    letI : Fact (below v).Prime := ⟨below_prime v⟩
    weightSum (keyWeight (below v) (fun r => theta - (r : O) ∈ v.asIdeal)) (rowKeys rs) =
      weightSum (factorWeight v) (rs.map Row.data) := by
  classical
  letI : Fact (below v).Prime := ⟨below_prime v⟩
  let hit : ℕ → Prop := fun r => theta - (r : O) ∈ v.asIdeal
  let active : ℤ × ℕ → Prop := fun r => integralFactor r.1 r.2 ∈ v.asIdeal
  have hrow {r : Row} (hm : r ∈ rs) : rowTest r = true := List.all_eq_true.mp ok r hm
  have hc : ∀ r ∈ rs, ∀ t ∈ r.terms, below v ∣ t.1.1 → (active r.data ↔ hit t.1.2) := by
    intro r hr t ht hd
    change (integralFactor r.data.1 r.data.2 ∈ v.asIdeal) ↔ theta - (t.1.2 : O) ∈ v.asIdeal
    have hb := scalar_not_dvd _ hp r.data (rowTest_spec (hrow hr)).1.2.2.2.2
    have hd' : (below v : ℤ) ∣ (t.1.1 : ℤ) := by exact_mod_cast hd
    rw [literal_factor]
    exact sub_mul_mem_iff v rfl _ _ _ hb
      (hd'.trans ((rowTest_spec (hrow hr)).2 t ht).2)
  rw [rows_sound (below v) hit active rs ok hp hc]
  unfold weightSum
  apply congrArg List.sum
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro r hr
  exact (factorWeight_eq_of_rowTest v (below v) rfl hp r (hrow hr)).symm

/-- Evaluation of the factor list equals the parity of its actual product. -/
theorem weightSum_factorWeight_eq_cast_neg_log (v : HeightOneSpectrum O) (ds : List (ℤ × ℕ)) :
    weightSum (factorWeight v) ds = ((-(v.intValuation (integralProduct ds)).log : ℤ) : ZMod 2) := by
  induction ds with
  | nil => simp [integralProduct, WithZero.log_one]
  | cons d ds ih =>
    have heq : integralProduct (d :: ds) = integralFactor d.1 d.2 * integralProduct ds := rfl
    rw [weightSum_cons, ih, heq, map_mul, WithZero.log_mul
      (v.intValuation_ne_zero _ (integralFactor_ne_zero _ _))
      (v.intValuation_ne_zero _ (integralProduct_ne_zero ds)), neg_add_rev, Int.cast_add, add_comm]
    rfl

/-- The proof of evenness from checked rows works uniformly at every actual
prime off the support. No asserted factorization or list of such primes is used. -/
theorem even_valuation_of_checked_rows (rs : List Row) (ok : rs.all rowTest = true)
    (hzero : ∀ w : Key → ZMod 2, weightSum w (rowKeys rs) = 0)
    (v : HeightOneSpectrum O) (hp : ¬ below v ∣ smallBase) :
    Even ((v.valuation K) (algebraMap O K (integralProduct (rs.map Row.data)))).log := by
  classical
  letI : Fact (below v).Prime := ⟨below_prime v⟩
  have h := rowKeys_sound_at_prime v rs ok hp
  rw [hzero, weightSum_factorWeight_eq_cast_neg_log] at h
  have h' := h.symm
  rw [Int.cast_neg, neg_eq_zero] at h'
  rw [v.valuation_of_algebraMap]
  exact ZMod.intCast_eq_zero_iff_even.mp h'

#print sig rowKeys_sound_at_prime
#print sig even_valuation_of_checked_rows
#print axioms rowKeys_sound_at_prime
#print axioms even_valuation_of_checked_rows

end

end Elkies28.K28NormParity
