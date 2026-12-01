import K28EtaGenerator

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28PrimeElevenThirteen

noncomputable section

open Elkies28.K28EtaGenerator Elkies28.K28PrimeThree

/-- A linear and a quadratic factor modulo a prime yield a two-element fibre
whenever their normalized-factor list is established. -/
theorem card_primesOver_eta_two (p : ℕ) [Fact p.Prime]
    (hexp : ¬ p ∣ RingOfIntegers.exponent eta) (r : ZMod p)
    (g : (ZMod p)[X]) (hg : g.natDegree = 2)
    (hfac : normalizedFactors (q.map (Int.castRingHom (ZMod p))) =
      (X + C r) ::ₘ g ::ₘ 0) :
    Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 := by
  rw [Nat.card_congr
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  change (normalizedFactors
    ((minpoly ℤ eta).map (Int.castRingHom (ZMod p)))).toFinset.card = 2
  rw [minpoly_eta, hfac]
  apply Multiset.toFinset_card_of_nodup
  have hne : (X + C r : (ZMod p)[X]) ≠ g := by
    intro h
    have h' := congrArg Polynomial.natDegree h
    have hlin : (X + C r : (ZMod p)[X]).natDegree = 1 := by compute_degree!
    rw [hlin, hg] at h'
    norm_num at h'
  refine Multiset.nodup_cons.mpr ⟨?_, Multiset.nodup_cons.mpr ⟨?_, ?_⟩⟩
  · simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using hne
  · simp only [Multiset.notMem_zero, not_false_eq_true]
  · simp

namespace Eleven

theorem qNormDeriv_not_dvd : ¬ 11 ∣ qNormDeriv.natAbs := by
  norm_num [qNormDeriv, qA, qB, qC]

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem not_dvd_exponent : ¬ 11 ∣ RingOfIntegers.exponent eta := by
  intro h
  have h' := h.trans (Elkies28.K28PrimeThree.exponent_dvd_norm_derivative eta eta_generates)
  rw [norm_derivative_eta_int] at h'
  exact qNormDeriv_not_dvd h'

def quadratic : (ZMod 11)[X] := X ^ 2 + C 9 * X + C 2

def factors : Multiset ((ZMod 11)[X]) := (X + C 3) ::ₘ quadratic ::ₘ 0

theorem q_map_eleven : q.map (Int.castRingHom (ZMod 11)) = factors.prod := by
  change q.map (Int.castRingHom (ZMod 11)) = (X + C 3) * (quadratic * 1)
  simp only [q, quadratic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 11) qA = 1 from by decide,
    show Int.castRingHom (ZMod 11) qB = 7 from by decide,
    show Int.castRingHom (ZMod 11) qC = 6 from by decide]
  simp only [C_ofNat]
  norm_num
  ring_nf
  norm_num
  simp only [← C_ofNat, show (29 : ZMod 11) = 7 by decide,
    show (12 : ZMod 11) = 1 by decide, C_1, mul_one]

theorem quadratic_monic : quadratic.Monic := by
  simp only [quadratic]
  monicity!

theorem quadratic_natDegree : quadratic.natDegree = 2 := by
  simp only [quadratic]
  compute_degree!

theorem quadratic_no_root : ∀ x : ZMod 11, ¬ quadratic.IsRoot x := by
  intro x hx
  simp only [quadratic, IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide

theorem quadratic_irreducible : Irreducible quadratic := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · norm_num [quadratic_natDegree]
  · norm_num [quadratic_natDegree]
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

theorem normalizedFactors_q : normalizedFactors (q.map (Int.castRingHom (ZMod 11))) =
    factors := by
  have hi : ∀ r ∈ factors, Irreducible r := by
    intro r hr
    simp only [factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hr
    rcases hr with rfl | rfl
    · simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-3 : ZMod 11))
    · exact quadratic_irreducible
  rw [q_map_eleven, normalizedFactors_prod_eq factors hi]
  simp only [factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_add_C (3 : ZMod 11)).normalize_eq_self,
    quadratic_monic.normalize_eq_self]

theorem card_primesOver :
    Nat.card ((Ideal.span {(11 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 :=
  card_primesOver_eta_two 11 not_dvd_exponent 3 quadratic quadratic_natDegree
    normalizedFactors_q

end Eleven

namespace Thirteen

theorem qNormDeriv_not_dvd : ¬ 13 ∣ qNormDeriv.natAbs := by
  norm_num [qNormDeriv, qA, qB, qC]

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

theorem not_dvd_exponent : ¬ 13 ∣ RingOfIntegers.exponent eta := by
  intro h
  have h' := h.trans (Elkies28.K28PrimeThree.exponent_dvd_norm_derivative eta eta_generates)
  rw [norm_derivative_eta_int] at h'
  exact qNormDeriv_not_dvd h'

def quadratic : (ZMod 13)[X] := X ^ 2 + C 5 * X + C 5

def factors : Multiset ((ZMod 13)[X]) := (X + C 9) ::ₘ quadratic ::ₘ 0

theorem q_map_thirteen : q.map (Int.castRingHom (ZMod 13)) = factors.prod := by
  change q.map (Int.castRingHom (ZMod 13)) = (X + C 9) * (quadratic * 1)
  simp only [q, quadratic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 13) qA = 1 from by decide,
    show Int.castRingHom (ZMod 13) qB = 11 from by decide,
    show Int.castRingHom (ZMod 13) qC = 6 from by decide]
  simp only [C_ofNat]
  norm_num
  ring_nf
  norm_num
  simp only [← C_ofNat, show (45 : ZMod 13) = 6 by decide,
    show (50 : ZMod 13) = 11 by decide, show (14 : ZMod 13) = 1 by decide, C_1, mul_one]

theorem quadratic_monic : quadratic.Monic := by
  simp only [quadratic]
  monicity!

theorem quadratic_natDegree : quadratic.natDegree = 2 := by
  simp only [quadratic]
  compute_degree!

theorem quadratic_no_root : ∀ x : ZMod 13, ¬ quadratic.IsRoot x := by
  intro x hx
  simp only [quadratic, IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide

theorem quadratic_irreducible : Irreducible quadratic := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · norm_num [quadratic_natDegree]
  · norm_num [quadratic_natDegree]
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

theorem normalizedFactors_q : normalizedFactors (q.map (Int.castRingHom (ZMod 13))) =
    factors := by
  have hi : ∀ r ∈ factors, Irreducible r := by
    intro r hr
    simp only [factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hr
    rcases hr with rfl | rfl
    · simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-9 : ZMod 13))
    · exact quadratic_irreducible
  rw [q_map_thirteen, normalizedFactors_prod_eq factors hi]
  simp only [factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_add_C (9 : ZMod 13)).normalize_eq_self,
    quadratic_monic.normalize_eq_self]

theorem card_primesOver :
    Nat.card ((Ideal.span {(13 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 :=
  card_primesOver_eta_two 13 not_dvd_exponent 9 quadratic quadratic_natDegree
    normalizedFactors_q

end Thirteen

#print axioms Elkies28.K28PrimeElevenThirteen.card_primesOver_eta_two
#print axioms Elkies28.K28PrimeElevenThirteen.Eleven.normalizedFactors_q
#print axioms Elkies28.K28PrimeElevenThirteen.Eleven.card_primesOver
#print axioms Elkies28.K28PrimeElevenThirteen.Thirteen.normalizedFactors_q
#print axioms Elkies28.K28PrimeElevenThirteen.Thirteen.card_primesOver

end
end Elkies28.K28PrimeElevenThirteen
