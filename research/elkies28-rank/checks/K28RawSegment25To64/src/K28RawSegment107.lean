/-
Actual retained factor-base columns 31--33, in literal raw-file order:
`107 r16`, `107 r33`, `107 r72`.  Their translated roots are
respectively 30, 75, 2.  All ideals belong to the genuine maximal
order `𝓞 K28Cubic.K`; the complete split fibre, e=f=1, absolute norms and
the scalar ordinary-class relation at zero-based row 133647 are proved.
No class-group generation or relation-rank assumption is used.
-/
import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawSegment107

noncomputable section

open Elkies28.K28PrimeThree

local instance : Fact (Nat.Prime 107) := ⟨by norm_num⟩

/-- The conductor exponent is coprime to 107, certified by the derivative norm. -/
theorem not_oneHundredSeven_dvd_exponent : ¬ 107 ∣ RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at h'

/-- Actual roots of the translated K28 cubic modulo 107. -/
def t30 : ℤ := 30
def t75 : ℤ := 75
def t2 : ℤ := 2

/-- The literal raw labels `r16`, `r33`, `r72` as residues modulo 107. -/
def rawRoot16 : ZMod 107 := 16
def rawRoot33 : ZMod 107 := 33
def rawRoot72 : ZMod 107 := 72

/-- Evaluation of the translated monic model modulo 107. -/
def hEval (t : ZMod 107) : ZMod 107 :=
  t ^ 3 + (K28Cubic.cubA : ZMod 107) * t + (K28Cubic.cubC : ZMod 107)

/-- Evaluation of the original, nonmonic raw model modulo 107. -/
def rawEval (r : ZMod 107) : ZMod 107 :=
  (K28Cubic.c1 : ZMod 107) * r ^ 3 + (K28Cubic.c2 : ZMod 107) * r ^ 2 +
    (K28Cubic.c3 : ZMod 107) * r + (K28Cubic.c4 : ZMod 107)

/-- The raw/translated model-change identity, valid directly modulo 107.
This is the finite-field version used by the root-labelled factor base. -/
lemma rawEval_model_change (r t : ZMod 107)
    (hrt : -((K28Cubic.c1 : ZMod 107) * r + (K28Cubic.k : ZMod 107)) = t) :
    (K28Cubic.c1 : ZMod 107) ^ 3 * rawEval r = -(K28Cubic.c1 : ZMod 107) * hEval t := by
  rw [← hrt]
  norm_num [rawEval, hEval, K28Cubic.c1, K28Cubic.c2, K28Cubic.c3, K28Cubic.c4,
    K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]
  ring

lemma rawRoot16_model_change :
    -((K28Cubic.c1 : ZMod 107) * rawRoot16 + (K28Cubic.k : ZMod 107)) = t30 := by
  decide
lemma rawRoot33_model_change :
    -((K28Cubic.c1 : ZMod 107) * rawRoot33 + (K28Cubic.k : ZMod 107)) = t75 := by
  decide
lemma rawRoot72_model_change :
    -((K28Cubic.c1 : ZMod 107) * rawRoot72 + (K28Cubic.k : ZMod 107)) = t2 := by
  decide

lemma hEval_t30 : hEval t30 = 0 := by
  decide
lemma hEval_t75 : hEval t75 = 0 := by
  decide
lemma hEval_t2 : hEval t2 = 0 := by
  decide

lemma c1_oneHundredSeven_ne_zero : (K28Cubic.c1 : ZMod 107) ≠ 0 := by
  decide

/-- The raw labels are actual roots of the original raw polynomial modulo 107. -/
theorem rawRoot16_is_root : rawEval rawRoot16 = 0 := by
  have h := rawEval_model_change rawRoot16 t30 rawRoot16_model_change
  rw [hEval_t30, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_oneHundredSeven_ne_zero)
theorem rawRoot33_is_root : rawEval rawRoot33 = 0 := by
  have h := rawEval_model_change rawRoot33 t75 rawRoot33_model_change
  rw [hEval_t75, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_oneHundredSeven_ne_zero)
theorem rawRoot72_is_root : rawEval rawRoot72 = 0 := by
  have h := rawEval_model_change rawRoot72 t2 rawRoot72_model_change
  rw [hEval_t2, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_oneHundredSeven_ne_zero)

/-- Integral lifts of the three linear factors modulo 107. -/
def Q30 : ℤ[X] := X - C t30
def Q75 : ℤ[X] := X - C t75
def Q2 : ℤ[X] := X - C t2

lemma Q30_map : Q30.map (Int.castRingHom (ZMod 107)) = X - C (t30 : ZMod 107) := by
  simp [Q30]
lemma Q75_map : Q75.map (Int.castRingHom (ZMod 107)) = X - C (t75 : ZMod 107) := by
  simp [Q75]
lemma Q2_map : Q2.map (Int.castRingHom (ZMod 107)) = X - C (t2 : ZMod 107) := by
  simp [Q2]

/-- The full three-factor decomposition; its primes are the three retained
primes above 107 in the scalar raw row, in the literal raw-root order. -/
def oneHundredSevenFactors : Multiset ((ZMod 107)[X]) :=
  (X - C (t30 : ZMod 107)) ::ₘ (X - C (t75 : ZMod 107)) ::ₘ
    (X - C (t2 : ZMod 107)) ::ₘ 0

lemma h_map_oneHundredSeven :
    K28Cubic.h.map (Int.castRingHom (ZMod 107)) = oneHundredSevenFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 107)) =
    (X - C (t30 : ZMod 107)) * ((X - C (t75 : ZMod 107)) *
      ((X - C (t2 : ZMod 107)) * 1))
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 107) K28Cubic.cubA = 106 by decide,
    show Int.castRingHom (ZMod 107) K28Cubic.cubC = 101 by decide]
  norm_num [t30, t75, t2]
  have hsum : (30 : ZMod 107) + 75 + 2 = 0 := by decide
  have hsumC : (C (30 : ZMod 107) : (ZMod 107)[X]) + C 75 + C 2 = 0 := by
    simpa only [C_add, C_0] using congrArg (C : ZMod 107 → (ZMod 107)[X]) hsum
  have hpair : (30 : ZMod 107) * 75 + 30 * 2 + 75 * 2 = 106 := by decide
  have hpairC : (C (30 : ZMod 107) : (ZMod 107)[X]) * C 75 + C 30 * C 2 +
      C 75 * C 2 = C 106 := by
    simpa only [C_add, C_mul] using congrArg (C : ZMod 107 → (ZMod 107)[X]) hpair
  have hprod : (30 : ZMod 107) * 75 * 2 = -101 := by decide
  have hprodC : (C (30 : ZMod 107) : (ZMod 107)[X]) * C 75 * C 2 = -C 101 := by
    simpa only [C_mul, C_neg] using congrArg (C : ZMod 107 → (ZMod 107)[X]) hprod
  linear_combination X ^ 2 * hsumC - X * hpairC + hprodC

lemma normalizedFactors_h_map_oneHundredSeven :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 107))) = oneHundredSevenFactors := by
  have hi : ∀ q ∈ oneHundredSevenFactors, Irreducible q := by
    intro q hq
    simp only [oneHundredSevenFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
  rw [h_map_oneHundredSeven, normalizedFactors_prod_eq oneHundredSevenFactors hi]
  simp only [oneHundredSevenFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t30 : ZMod 107)).normalize_eq_self,
    (monic_X_sub_C (t75 : ZMod 107)).normalize_eq_self,
    (monic_X_sub_C (t2 : ZMod 107)).normalize_eq_self]

lemma Q30_mem : Q30.map (Int.castRingHom (ZMod 107)) ∈
    RingOfIntegers.monicFactorsMod theta 107 := by
  change Q30.map (Int.castRingHom (ZMod 107)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 107)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredSeven]
  simp [oneHundredSevenFactors, Q30_map]

lemma Q75_mem : Q75.map (Int.castRingHom (ZMod 107)) ∈
    RingOfIntegers.monicFactorsMod theta 107 := by
  change Q75.map (Int.castRingHom (ZMod 107)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 107)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredSeven]
  simp [oneHundredSevenFactors, Q75_map]

lemma Q2_mem : Q2.map (Int.castRingHom (ZMod 107)) ∈
    RingOfIntegers.monicFactorsMod theta 107 := by
  change Q2.map (Int.castRingHom (ZMod 107)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 107)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredSeven]
  simp [oneHundredSevenFactors, Q2_map]

/-- Genuine prime ideals of the maximal order associated to the three roots. -/
noncomputable def prime30 : (Ideal.span {(107 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredSeven_dvd_exponent).symm ⟨Q30.map _, Q30_mem⟩
noncomputable def prime75 : (Ideal.span {(107 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredSeven_dvd_exponent).symm ⟨Q75.map _, Q75_mem⟩
noncomputable def prime2 : (Ideal.span {(107 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredSeven_dvd_exponent).symm ⟨Q2.map _, Q2_mem⟩

lemma prime30_eq_span : prime30.1 = Ideal.span
    {(107 : 𝓞 K28Cubic.K), aeval theta Q30} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredSeven_dvd_exponent Q30_mem
lemma prime75_eq_span : prime75.1 = Ideal.span
    {(107 : 𝓞 K28Cubic.K), aeval theta Q75} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredSeven_dvd_exponent Q75_mem
lemma prime2_eq_span : prime2.1 = Ideal.span
    {(107 : 𝓞 K28Cubic.K), aeval theta Q2} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredSeven_dvd_exponent Q2_mem

lemma hmap_oneHundredSeven_ne_zero : K28Cubic.h.map (Int.castRingHom (ZMod 107)) ≠ 0 :=
  (K28Cubic.h_monic.map _).ne_zero

lemma factors30_75_ne : (X - C (t30 : ZMod 107)) ≠ X - C (t75 : ZMod 107) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t30 : ZMod 107) = t75 := by simpa using h'
  exact (by decide : (t30 : ZMod 107) ≠ t75) he
lemma factors30_2_ne : (X - C (t30 : ZMod 107)) ≠ X - C (t2 : ZMod 107) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t30 : ZMod 107) = t2 := by simpa using h'
  exact (by decide : (t30 : ZMod 107) ≠ t2) he
lemma factors75_2_ne : (X - C (t75 : ZMod 107)) ≠ X - C (t2 : ZMod 107) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t75 : ZMod 107) = t2 := by simpa using h'
  exact (by decide : (t75 : ZMod 107) ≠ t2) he

lemma root30_ne_root75 : (t30 : ZMod 107) ≠ t75 := by decide
lemma root30_ne_root2 : (t30 : ZMod 107) ≠ t2 := by decide
lemma root75_ne_root2 : (t75 : ZMod 107) ≠ t2 := by decide

lemma prime30_ramification : prime30.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime30]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredSeven_dvd_exponent Q30_mem, minpoly_theta, Q30_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_oneHundredSeven, (monic_X_sub_C (t30 : ZMod 107)).normalize_eq_self]
  simp only [oneHundredSevenFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne factors30_75_ne,
    Multiset.count_cons_of_ne factors30_2_ne, Multiset.count_zero]

lemma prime75_ramification : prime75.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime75]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredSeven_dvd_exponent Q75_mem, minpoly_theta, Q75_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_oneHundredSeven, (monic_X_sub_C (t75 : ZMod 107)).normalize_eq_self]
  simp only [oneHundredSevenFactors]
  rw [Multiset.count_cons_of_ne factors30_75_ne.symm, Multiset.count_cons_self,
    Multiset.count_cons_of_ne factors75_2_ne, Multiset.count_zero]

lemma prime2_ramification : prime2.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime2]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredSeven_dvd_exponent Q2_mem, minpoly_theta, Q2_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_oneHundredSeven, (monic_X_sub_C (t2 : ZMod 107)).normalize_eq_self]
  simp only [oneHundredSevenFactors]
  rw [Multiset.count_cons_of_ne factors30_2_ne.symm,
    Multiset.count_cons_of_ne factors75_2_ne.symm, Multiset.count_cons_self,
    Multiset.count_zero]

lemma prime30_inertia : prime30.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime30]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredSeven_dvd_exponent Q30_mem, Q30_map, natDegree_X_sub_C]
lemma prime75_inertia : prime75.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime75]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredSeven_dvd_exponent Q75_mem, Q75_map, natDegree_X_sub_C]
lemma prime2_inertia : prime2.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime2]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredSeven_dvd_exponent Q2_mem, Q2_map, natDegree_X_sub_C]

/-- The three displayed ideals exhaust the fibre above 107. -/
lemma primesOver_oneHundredSeven_eq :
    (Ideal.span {(107 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {prime30.1, prime75.1, prime2.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(107 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredSeven_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredSeven_dvd_exponent P' : (ZMod 107)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map
          (Int.castRingHom (ZMod 107)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_oneHundredSeven] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_oneHundredSeven_dvd_exponent P' : (ZMod 107)[X]) =
          X - C (t30 : ZMod 107) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredSeven_dvd_exponent P' : (ZMod 107)[X]) = X - C (t75 : ZMod 107) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredSeven_dvd_exponent P' : (ZMod 107)[X]) = X - C (t2 : ZMod 107) := by
      simpa [oneHundredSevenFactors] using hf
    rcases hf' with h17 | h19 | h21
    · have hs : P' = prime30 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredSeven_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime30, Q30_map] using h17
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = prime75 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredSeven_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime75, Q75_map] using h19
      exact Or.inr (Or.inl (congrArg Subtype.val hs))
    · have hs : P' = prime2 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredSeven_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime2, Q2_map] using h21
      exact Or.inr (Or.inr (congrArg Subtype.val hs))
  · intro hP
    rcases hP with rfl | hP
    · exact prime30.2
    rcases hP with rfl | hP
    · exact prime75.2
    subst P
    exact prime2.2

lemma prime30_ne_prime75 : prime30.1 ≠ prime75.1 := by
  intro h
  have hs : prime30 = prime75 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(107 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredSeven_dvd_exponent z : (ZMod 107)[X])) hs
  have he' : Q30.map (Int.castRingHom (ZMod 107)) = Q75.map (Int.castRingHom (ZMod 107)) := by
    simpa [prime30, prime75] using he
  rw [Q30_map, Q75_map] at he'
  exact factors30_75_ne he'
lemma prime30_ne_prime2 : prime30.1 ≠ prime2.1 := by
  intro h
  have hs : prime30 = prime2 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(107 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredSeven_dvd_exponent z : (ZMod 107)[X])) hs
  have he' : Q30.map (Int.castRingHom (ZMod 107)) = Q2.map (Int.castRingHom (ZMod 107)) := by
    simpa [prime30, prime2] using he
  rw [Q30_map, Q2_map] at he'
  exact factors30_2_ne he'
lemma prime75_ne_prime2 : prime75.1 ≠ prime2.1 := by
  intro h
  have hs : prime75 = prime2 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(107 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredSeven_dvd_exponent z : (ZMod 107)[X])) hs
  have he' : Q75.map (Int.castRingHom (ZMod 107)) = Q2.map (Int.castRingHom (ZMod 107)) := by
    simpa [prime75, prime2] using he
  rw [Q75_map, Q2_map] at he'
  exact factors75_2_ne he'

lemma absNorm_prime30 : prime30.1.absNorm = 107 := by
  letI : prime30.1.LiesOver (Ideal.span {(107 : ℤ)}) := prime30.2.2
  have h := Ideal.pow_inertiaDeg (107 : ℕ) prime30.1
  rw [prime30_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime75 : prime75.1.absNorm = 107 := by
  letI : prime75.1.LiesOver (Ideal.span {(107 : ℤ)}) := prime75.2.2
  have h := Ideal.pow_inertiaDeg (107 : ℕ) prime75.1
  rw [prime75_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime2 : prime2.1.absNorm = 107 := by
  letI : prime2.1.LiesOver (Ideal.span {(107 : ℤ)}) := prime2.2.2
  have h := Ideal.pow_inertiaDeg (107 : ℕ) prime2.1
  rw [prime2_inertia, pow_one] at h
  exact h.symm

local instance span_oneHundredSeven_isMaximal : (Ideal.span {(107 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (107 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (107 : ℤ))).isMaximal (by simp)

/-- The literal ideal identity behind raw relation row 133647. -/
theorem scalar_oneHundredSeven_factorization :
    Ideal.span {(107 : 𝓞 K28Cubic.K)} = prime30.1 * prime75.1 * prime2.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(107 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_oneHundredSeven_eq, Set.toFinset_insert,
    Set.toFinset_singleton] at hmap
  simpa [prime30_ramification, prime75_ramification, prime2_ramification,
    prime30_ne_prime75, prime30_ne_prime2, prime75_ne_prime2, mul_assoc] using hmap

/-- The same three primes as height-one spectrum points. -/
noncomputable def v30 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime30.1
  isPrime := prime30.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime30.2
noncomputable def v75 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime75.1
  isPrime := prime75.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime75.2
noncomputable def v2 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime2.1
  isPrime := prime2.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime2.2

/-- The induced relation in the genuine ordinary ideal class group, using
Mathlib's ideal-class map directly. -/
theorem mk0_prime30_mul_prime75_mul_prime2 :
    ClassGroup.mk0 ⟨prime30.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime30.2)⟩ *
    ClassGroup.mk0 ⟨prime75.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime75.2)⟩ *
    ClassGroup.mk0 ⟨prime2.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime2.2)⟩ = 1 := by
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime30.1 * prime75.1 * prime2.1).IsPrincipal
  rw [← scalar_oneHundredSeven_factorization]
  exact ⟨107, rfl⟩

/-- Additive `hA` shape for the scalar raw row: all three retained
coordinates have coefficient one and their sum vanishes. -/
theorem raw_row_133647_additive :
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime30.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime30.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime75.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime75.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime2.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime2.2)⟩) = 0 := by
  simp only [one_zsmul]
  change Additive.ofMul (ClassGroup.mk0 ⟨prime30.1, _⟩ *
    ClassGroup.mk0 ⟨prime75.1, _⟩ * ClassGroup.mk0 ⟨prime2.1, _⟩) = Additive.ofMul 1
  rw [mk0_prime30_mul_prime75_mul_prime2]

/-- The three raw columns in their literal raw-file order. -/
noncomputable def rawFibre107 : Fin 3 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![v30, v75, v2]

/-- Their zero-based positions and `r`-labels in `Columns.txt`. -/
def rawOriginalColumn107 : Fin 3 → Nat := ![31, 32, 33]
def rawTag107 : Fin 3 → Nat := ![16, 33, 72]

@[simp] lemma rawOriginalColumn107_apply : rawOriginalColumn107 = ![31, 32, 33] := rfl
@[simp] lemma rawTag107_apply : rawTag107 = ![16, 33, 72] := rfl

/-- The scalar row transported with both its finite index family and its raw
ordering retained; no unordered fibre permutation is hidden. -/
theorem raw_row_133647_family :
    (1 : ℤ) • Additive.ofMul (rawFibre107 0).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre107 1).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre107 2).classGroupMk = 0 := by
  simpa [rawFibre107, HeightOneSpectrum.classGroupMk, v30, v75, v2] using raw_row_133647_additive

#print axioms Elkies28.K28RawSegment107.rawEval_model_change
#print axioms Elkies28.K28RawSegment107.rawRoot16_is_root
#print axioms Elkies28.K28RawSegment107.rawRoot33_is_root
#print axioms Elkies28.K28RawSegment107.rawRoot72_is_root
#print axioms Elkies28.K28RawSegment107.not_oneHundredSeven_dvd_exponent
#print axioms Elkies28.K28RawSegment107.h_map_oneHundredSeven
#print axioms Elkies28.K28RawSegment107.primesOver_oneHundredSeven_eq
#print axioms Elkies28.K28RawSegment107.scalar_oneHundredSeven_factorization
#print axioms Elkies28.K28RawSegment107.mk0_prime30_mul_prime75_mul_prime2
#print axioms Elkies28.K28RawSegment107.raw_row_133647_additive
#print axioms Elkies28.K28RawSegment107.raw_row_133647_family

#print axioms Elkies28.K28RawSegment107.absNorm_prime30
#print axioms Elkies28.K28RawSegment107.absNorm_prime75
#print axioms Elkies28.K28RawSegment107.absNorm_prime2

end
end Elkies28.K28RawSegment107
