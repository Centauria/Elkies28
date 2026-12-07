import K28SparseMain
import K28SeventeenTransport

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.PackedCSR

namespace Elkies28.K28SpecialRow19

noncomputable section

open Elkies28.K28OrdinaryPresentation
open Elkies28.K28SparseRowAssembly
open Elkies28.GeneralKummer
open Elkies28.IntermediatePrimes

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

local instance : (Ideal.span {(19 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 19

/-- The simple prime above 19, raw column 13. -/
noncomputable def u : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  Elkies28.K28Special.column013.prime

/-- The ramified prime above 19, raw column 14. -/
noncomputable def w : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  Elkies28.K28Special.column014.prime

lemma factors_ne : (X + C 4 : (ZMod 19)[X]) ≠ X + C 18 := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
  exact (by decide : (4 : ZMod 19) ≠ 18) h'

lemma w_ramification : w.asIdeal.ramificationIdx ℤ = 2 := by
  change ((primeOverQ delta 19 (Elkies28.K28Special.Qadd 18)
    not_nineteen_dvd_exponent_delta Elkies28.K28Special.Nineteen.mem18).1 :
      Ideal (𝓞 K28Cubic.K)).ramificationIdx ℤ = 2
  dsimp only [primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_nineteen_dvd_exponent_delta Elkies28.K28Special.Nineteen.mem18,
    Elkies28.K28Special.Qadd_map, minpoly_delta,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-((18 : ℕ) : ZMod 19)))),
    normalizedFactors_deltaPoly_nineteen,
    (monic_X_add_C ((18 : ℕ) : ZMod 19)).normalize_eq_self]
  simp [nineteenFactors, factors_ne.symm] <;> norm_num

lemma u_ramification : u.asIdeal.ramificationIdx ℤ = 1 := by
  change ((primeOverQ delta 19 (Elkies28.K28Special.Qadd 4)
    not_nineteen_dvd_exponent_delta Elkies28.K28Special.Nineteen.mem4).1 :
      Ideal (𝓞 K28Cubic.K)).ramificationIdx ℤ = 1
  dsimp only [primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_nineteen_dvd_exponent_delta Elkies28.K28Special.Nineteen.mem4,
    Elkies28.K28Special.Qadd_map, minpoly_delta,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-((4 : ℕ) : ZMod 19)))),
    normalizedFactors_deltaPoly_nineteen,
    (monic_X_add_C ((4 : ℕ) : ZMod 19)).normalize_eq_self]
  have hne : (4 : ZMod 19) ≠ 18 := by decide
  simp [nineteenFactors, hne, hne.symm]

lemma w_ne_u : w.asIdeal ≠ u.asIdeal := by
  intro h
  have he := congrArg (fun I : Ideal (𝓞 K28Cubic.K) => I.ramificationIdx ℤ) h
  rw [w_ramification, u_ramification] at he
  omega

/-- The two special columns exhaust the fibre above 19. -/
theorem primesOver_eq_pair :
    (Ideal.span {(19 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {w.asIdeal, u.asIdeal} := by
  have hcard : ((Ideal.span {(19 : ℤ)}).primesOver (𝓞 K28Cubic.K)).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact card_primesOver_nineteen
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact Elkies28.K28Special.column014.mem_primesOver
    · exact Elkies28.K28Special.column013.mem_primesOver
  · rw [hcard, Set.ncard_pair w_ne_u]
  · exact IsDedekindDomain.primesOver_finite _ _

/-- The exact maximal-order decomposition `(19) = w²u`. -/
theorem span_eq_ramified_sq_mul_simple :
    Ideal.span {(19 : 𝓞 K28Cubic.K)} = w.asIdeal ^ 2 * u.asIdeal := by
  have hfactor := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (p := Ideal.span {(19 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hfactor
  simp only [Set.image_singleton] at hfactor
  simp only [primesOver_eq_pair] at hfactor
  simpa [w_ne_u, w_ramification, u_ramification] using hfactor

/-- The induced ordinary ideal-class relation. -/
theorem classGroupMk_ramified_sq_mul_simple_eq_one :
    w.classGroupMk ^ 2 * u.classGroupMk = 1 := by
  change (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) ^ 2 *
    ClassGroup.mk0 ⟨u.asIdeal, mem_nonZeroDivisors_of_ne_zero u.ne_bot⟩ = 1
  rw [← map_pow, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (w.asIdeal ^ 2 * u.asIdeal).IsPrincipal
  rw [← span_eq_ramified_sq_mul_simple]
  infer_instance

/-- The exceptional scalar row above 19 is the literal retained image of the
exact decomposition just established. -/
theorem ordinaryPi_A_row_133644 :
    ordinaryPi (FullData.A.row (133644 : Fin 149155)) = 0 := by
  have hdecode : decode 131072 32 (FullData.rowCode 133644) =
      [(13, 2), (14, 4)] := by decide +kernel
  have hu : UniqueCols [(13, 2), (14, 4)] := by decide
  have hb : ∀ e ∈ [(13, 2), (14, 4)], e.1 < 92945 := by decide
  have ht0 : rawEntryTerm (13, 2) =
      (1 : ℤ) • Additive.ofMul u.classGroupMk := by rfl
  have ht1 : rawEntryTerm (14, 4) =
      (2 : ℤ) • Additive.ofMul w.classGroupMk := by rfl
  have hzero : (1 : ℤ) • Additive.ofMul u.classGroupMk +
      ((2 : ℤ) • Additive.ofMul w.classGroupMk + 0) = 0 := by
    calc
      _ = (2 : ℤ) • Additive.ofMul w.classGroupMk +
          (1 : ℤ) • Additive.ofMul u.classGroupMk := by abel
      _ = Additive.ofMul (w.classGroupMk ^ 2 * u.classGroupMk) := by
        simp [two_zsmul, pow_two]
      _ = Additive.ofMul 1 :=
        congrArg Additive.ofMul classGroupMk_ramified_sq_mul_simple_eq_one
      _ = 0 := rfl
  have hrel : ([(13, 2), (14, 4)].map rawEntryTerm).sum = 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1]
    exact hzero
  exact ordinaryPi_A_of_decoded_entry_sum (133644 : Fin 149155) _ hdecode hu hb hrel

#print sig Elkies28.K28SpecialRow19.span_eq_ramified_sq_mul_simple
#print sig Elkies28.K28SpecialRow19.classGroupMk_ramified_sq_mul_simple_eq_one
#print sig Elkies28.K28SpecialRow19.ordinaryPi_A_row_133644
#print axioms Elkies28.K28SpecialRow19.w_ramification
#print axioms Elkies28.K28SpecialRow19.u_ramification
#print axioms Elkies28.K28SpecialRow19.span_eq_ramified_sq_mul_simple
#print axioms Elkies28.K28SpecialRow19.classGroupMk_ramified_sq_mul_simple_eq_one
#print axioms Elkies28.K28SpecialRow19.ordinaryPi_A_row_133644

end
end Elkies28.K28SpecialRow19
