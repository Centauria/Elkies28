/-
Actual retained factor-base columns 48--50, in literal raw-file order:
`211 r19`, `211 r157`, `211 r200`.  Their translated roots are
respectively 194, 13, 4.  All ideals belong to the genuine maximal
order `𝓞 K28Cubic.K`; the complete split fibre, e=f=1, absolute norms and
the scalar ordinary-class relation at zero-based row 133650 are proved.
No class-group generation or relation-rank assumption is used.
-/
import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawSegment211

noncomputable section

open Elkies28.K28PrimeThree

local instance : Fact (Nat.Prime 211) := ⟨by norm_num⟩

/-- The conductor exponent is coprime to 211, certified by the derivative norm. -/
theorem not_p211_dvd_exponent : ¬ 211 ∣ RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at h'

/-- Actual roots of the translated K28 cubic modulo 211. -/
def t194 : ℤ := 194
def t13 : ℤ := 13
def t4 : ℤ := 4

/-- The literal raw labels `r19`, `r157`, `r200` as residues modulo 211. -/
def rawRoot19 : ZMod 211 := 19
def rawRoot157 : ZMod 211 := 157
def rawRoot200 : ZMod 211 := 200

/-- Evaluation of the translated monic model modulo 211. -/
def hEval (t : ZMod 211) : ZMod 211 :=
  t ^ 3 + (K28Cubic.cubA : ZMod 211) * t + (K28Cubic.cubC : ZMod 211)

/-- Evaluation of the original, nonmonic raw model modulo 211. -/
def rawEval (r : ZMod 211) : ZMod 211 :=
  (K28Cubic.c1 : ZMod 211) * r ^ 3 + (K28Cubic.c2 : ZMod 211) * r ^ 2 +
    (K28Cubic.c3 : ZMod 211) * r + (K28Cubic.c4 : ZMod 211)

/-- The raw/translated model-change identity, valid directly modulo 211.
This is the finite-field version used by the root-labelled factor base. -/
lemma rawEval_model_change (r t : ZMod 211)
    (hrt : -((K28Cubic.c1 : ZMod 211) * r + (K28Cubic.k : ZMod 211)) = t) :
    (K28Cubic.c1 : ZMod 211) ^ 3 * rawEval r = -(K28Cubic.c1 : ZMod 211) * hEval t := by
  rw [← hrt]
  norm_num [rawEval, hEval, K28Cubic.c1, K28Cubic.c2, K28Cubic.c3, K28Cubic.c4,
    K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]
  ring

lemma rawRoot19_model_change :
    -((K28Cubic.c1 : ZMod 211) * rawRoot19 + (K28Cubic.k : ZMod 211)) = t194 := by
  decide
lemma rawRoot157_model_change :
    -((K28Cubic.c1 : ZMod 211) * rawRoot157 + (K28Cubic.k : ZMod 211)) = t13 := by
  decide
lemma rawRoot200_model_change :
    -((K28Cubic.c1 : ZMod 211) * rawRoot200 + (K28Cubic.k : ZMod 211)) = t4 := by
  decide

lemma hEval_t194 : hEval t194 = 0 := by
  decide
lemma hEval_t13 : hEval t13 = 0 := by
  decide
lemma hEval_t4 : hEval t4 = 0 := by
  decide

lemma c1_p211_ne_zero : (K28Cubic.c1 : ZMod 211) ≠ 0 := by
  decide

/-- The raw labels are actual roots of the original raw polynomial modulo 211. -/
theorem rawRoot19_is_root : rawEval rawRoot19 = 0 := by
  have h := rawEval_model_change rawRoot19 t194 rawRoot19_model_change
  rw [hEval_t194, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p211_ne_zero)
theorem rawRoot157_is_root : rawEval rawRoot157 = 0 := by
  have h := rawEval_model_change rawRoot157 t13 rawRoot157_model_change
  rw [hEval_t13, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p211_ne_zero)
theorem rawRoot200_is_root : rawEval rawRoot200 = 0 := by
  have h := rawEval_model_change rawRoot200 t4 rawRoot200_model_change
  rw [hEval_t4, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p211_ne_zero)

/-- Integral lifts of the three linear factors modulo 211. -/
def Q194 : ℤ[X] := X - C t194
def Q13 : ℤ[X] := X - C t13
def Q4 : ℤ[X] := X - C t4

lemma Q194_map : Q194.map (Int.castRingHom (ZMod 211)) = X - C (t194 : ZMod 211) := by
  simp [Q194]
lemma Q13_map : Q13.map (Int.castRingHom (ZMod 211)) = X - C (t13 : ZMod 211) := by
  simp [Q13]
lemma Q4_map : Q4.map (Int.castRingHom (ZMod 211)) = X - C (t4 : ZMod 211) := by
  simp [Q4]

/-- The full three-factor decomposition; its primes are the three retained
primes above 211 in the scalar raw row, in the literal raw-root order. -/
def p211Factors : Multiset ((ZMod 211)[X]) :=
  (X - C (t194 : ZMod 211)) ::ₘ (X - C (t13 : ZMod 211)) ::ₘ
    (X - C (t4 : ZMod 211)) ::ₘ 0

lemma h_map_p211 :
    K28Cubic.h.map (Int.castRingHom (ZMod 211)) = p211Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 211)) =
    (X - C (t194 : ZMod 211)) * ((X - C (t13 : ZMod 211)) *
      ((X - C (t4 : ZMod 211)) * 1))
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 211) K28Cubic.cubA = 185 by decide,
    show Int.castRingHom (ZMod 211) K28Cubic.cubC = 40 by decide]
  norm_num [t194, t13, t4]
  have hsum : (194 : ZMod 211) + 13 + 4 = 0 := by decide
  have hsumC : (C (194 : ZMod 211) : (ZMod 211)[X]) + C 13 + C 4 = 0 := by
    simpa only [C_add, C_0] using congrArg (C : ZMod 211 → (ZMod 211)[X]) hsum
  have hpair : (194 : ZMod 211) * 13 + 194 * 4 + 13 * 4 = 185 := by decide
  have hpairC : (C (194 : ZMod 211) : (ZMod 211)[X]) * C 13 + C 194 * C 4 +
      C 13 * C 4 = C 185 := by
    simpa only [C_add, C_mul] using congrArg (C : ZMod 211 → (ZMod 211)[X]) hpair
  have hprod : (194 : ZMod 211) * 13 * 4 = -40 := by decide
  have hprodC : (C (194 : ZMod 211) : (ZMod 211)[X]) * C 13 * C 4 = -C 40 := by
    simpa only [C_mul, C_neg] using congrArg (C : ZMod 211 → (ZMod 211)[X]) hprod
  linear_combination X ^ 2 * hsumC - X * hpairC + hprodC

lemma normalizedFactors_h_map_p211 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 211))) = p211Factors := by
  have hi : ∀ q ∈ p211Factors, Irreducible q := by
    intro q hq
    simp only [p211Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
  rw [h_map_p211, normalizedFactors_prod_eq p211Factors hi]
  simp only [p211Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t194 : ZMod 211)).normalize_eq_self,
    (monic_X_sub_C (t13 : ZMod 211)).normalize_eq_self,
    (monic_X_sub_C (t4 : ZMod 211)).normalize_eq_self]

lemma Q194_mem : Q194.map (Int.castRingHom (ZMod 211)) ∈
    RingOfIntegers.monicFactorsMod theta 211 := by
  change Q194.map (Int.castRingHom (ZMod 211)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 211)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p211]
  simp [p211Factors, Q194_map]

lemma Q13_mem : Q13.map (Int.castRingHom (ZMod 211)) ∈
    RingOfIntegers.monicFactorsMod theta 211 := by
  change Q13.map (Int.castRingHom (ZMod 211)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 211)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p211]
  simp [p211Factors, Q13_map]

lemma Q4_mem : Q4.map (Int.castRingHom (ZMod 211)) ∈
    RingOfIntegers.monicFactorsMod theta 211 := by
  change Q4.map (Int.castRingHom (ZMod 211)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 211)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p211]
  simp [p211Factors, Q4_map]

/-- Genuine prime ideals of the maximal order associated to the three roots. -/
noncomputable def prime194 : (Ideal.span {(211 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p211_dvd_exponent).symm ⟨Q194.map _, Q194_mem⟩
noncomputable def prime13 : (Ideal.span {(211 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p211_dvd_exponent).symm ⟨Q13.map _, Q13_mem⟩
noncomputable def prime4 : (Ideal.span {(211 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p211_dvd_exponent).symm ⟨Q4.map _, Q4_mem⟩

lemma prime194_eq_span : prime194.1 = Ideal.span
    {(211 : 𝓞 K28Cubic.K), aeval theta Q194} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p211_dvd_exponent Q194_mem
lemma prime13_eq_span : prime13.1 = Ideal.span
    {(211 : 𝓞 K28Cubic.K), aeval theta Q13} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p211_dvd_exponent Q13_mem
lemma prime4_eq_span : prime4.1 = Ideal.span
    {(211 : 𝓞 K28Cubic.K), aeval theta Q4} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p211_dvd_exponent Q4_mem

lemma hmap_p211_ne_zero : K28Cubic.h.map (Int.castRingHom (ZMod 211)) ≠ 0 :=
  (K28Cubic.h_monic.map _).ne_zero

lemma factors194_13_ne : (X - C (t194 : ZMod 211)) ≠ X - C (t13 : ZMod 211) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t194 : ZMod 211) = t13 := by simpa using h'
  exact (by decide : (t194 : ZMod 211) ≠ t13) he
lemma factors194_4_ne : (X - C (t194 : ZMod 211)) ≠ X - C (t4 : ZMod 211) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t194 : ZMod 211) = t4 := by simpa using h'
  exact (by decide : (t194 : ZMod 211) ≠ t4) he
lemma factors13_4_ne : (X - C (t13 : ZMod 211)) ≠ X - C (t4 : ZMod 211) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t13 : ZMod 211) = t4 := by simpa using h'
  exact (by decide : (t13 : ZMod 211) ≠ t4) he

lemma root194_ne_root13 : (t194 : ZMod 211) ≠ t13 := by decide
lemma root194_ne_root4 : (t194 : ZMod 211) ≠ t4 := by decide
lemma root13_ne_root4 : (t13 : ZMod 211) ≠ t4 := by decide

lemma prime194_ramification : prime194.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime194]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p211_dvd_exponent Q194_mem, minpoly_theta, Q194_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p211, (monic_X_sub_C (t194 : ZMod 211)).normalize_eq_self]
  simp only [p211Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne factors194_13_ne,
    Multiset.count_cons_of_ne factors194_4_ne, Multiset.count_zero]

lemma prime13_ramification : prime13.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime13]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p211_dvd_exponent Q13_mem, minpoly_theta, Q13_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p211, (monic_X_sub_C (t13 : ZMod 211)).normalize_eq_self]
  simp only [p211Factors]
  rw [Multiset.count_cons_of_ne factors194_13_ne.symm, Multiset.count_cons_self,
    Multiset.count_cons_of_ne factors13_4_ne, Multiset.count_zero]

lemma prime4_ramification : prime4.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime4]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p211_dvd_exponent Q4_mem, minpoly_theta, Q4_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p211, (monic_X_sub_C (t4 : ZMod 211)).normalize_eq_self]
  simp only [p211Factors]
  rw [Multiset.count_cons_of_ne factors194_4_ne.symm,
    Multiset.count_cons_of_ne factors13_4_ne.symm, Multiset.count_cons_self,
    Multiset.count_zero]

lemma prime194_inertia : prime194.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime194]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p211_dvd_exponent Q194_mem, Q194_map, natDegree_X_sub_C]
lemma prime13_inertia : prime13.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime13]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p211_dvd_exponent Q13_mem, Q13_map, natDegree_X_sub_C]
lemma prime4_inertia : prime4.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime4]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p211_dvd_exponent Q4_mem, Q4_map, natDegree_X_sub_C]

/-- The three displayed ideals exhaust the fibre above 211. -/
lemma primesOver_p211_eq :
    (Ideal.span {(211 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {prime194.1, prime13.1, prime4.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(211 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p211_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p211_dvd_exponent P' : (ZMod 211)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map
          (Int.castRingHom (ZMod 211)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p211] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p211_dvd_exponent P' : (ZMod 211)[X]) =
          X - C (t194 : ZMod 211) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p211_dvd_exponent P' : (ZMod 211)[X]) = X - C (t13 : ZMod 211) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p211_dvd_exponent P' : (ZMod 211)[X]) = X - C (t4 : ZMod 211) := by
      simpa [p211Factors] using hf
    rcases hf' with h17 | h19 | h21
    · have hs : P' = prime194 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p211_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime194, Q194_map] using h17
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = prime13 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p211_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime13, Q13_map] using h19
      exact Or.inr (Or.inl (congrArg Subtype.val hs))
    · have hs : P' = prime4 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p211_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime4, Q4_map] using h21
      exact Or.inr (Or.inr (congrArg Subtype.val hs))
  · intro hP
    rcases hP with rfl | hP
    · exact prime194.2
    rcases hP with rfl | hP
    · exact prime13.2
    subst P
    exact prime4.2

lemma prime194_ne_prime13 : prime194.1 ≠ prime13.1 := by
  intro h
  have hs : prime194 = prime13 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(211 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p211_dvd_exponent z : (ZMod 211)[X])) hs
  have he' : Q194.map (Int.castRingHom (ZMod 211)) = Q13.map (Int.castRingHom (ZMod 211)) := by
    simpa [prime194, prime13] using he
  rw [Q194_map, Q13_map] at he'
  exact factors194_13_ne he'
lemma prime194_ne_prime4 : prime194.1 ≠ prime4.1 := by
  intro h
  have hs : prime194 = prime4 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(211 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p211_dvd_exponent z : (ZMod 211)[X])) hs
  have he' : Q194.map (Int.castRingHom (ZMod 211)) = Q4.map (Int.castRingHom (ZMod 211)) := by
    simpa [prime194, prime4] using he
  rw [Q194_map, Q4_map] at he'
  exact factors194_4_ne he'
lemma prime13_ne_prime4 : prime13.1 ≠ prime4.1 := by
  intro h
  have hs : prime13 = prime4 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(211 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p211_dvd_exponent z : (ZMod 211)[X])) hs
  have he' : Q13.map (Int.castRingHom (ZMod 211)) = Q4.map (Int.castRingHom (ZMod 211)) := by
    simpa [prime13, prime4] using he
  rw [Q13_map, Q4_map] at he'
  exact factors13_4_ne he'

lemma absNorm_prime194 : prime194.1.absNorm = 211 := by
  letI : prime194.1.LiesOver (Ideal.span {(211 : ℤ)}) := prime194.2.2
  have h := Ideal.pow_inertiaDeg (211 : ℕ) prime194.1
  rw [prime194_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime13 : prime13.1.absNorm = 211 := by
  letI : prime13.1.LiesOver (Ideal.span {(211 : ℤ)}) := prime13.2.2
  have h := Ideal.pow_inertiaDeg (211 : ℕ) prime13.1
  rw [prime13_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime4 : prime4.1.absNorm = 211 := by
  letI : prime4.1.LiesOver (Ideal.span {(211 : ℤ)}) := prime4.2.2
  have h := Ideal.pow_inertiaDeg (211 : ℕ) prime4.1
  rw [prime4_inertia, pow_one] at h
  exact h.symm

local instance span_p211_isMaximal : (Ideal.span {(211 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (211 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (211 : ℤ))).isMaximal (by simp)

/-- The literal ideal identity behind raw relation row 133650. -/
theorem scalar_p211_factorization :
    Ideal.span {(211 : 𝓞 K28Cubic.K)} = prime194.1 * prime13.1 * prime4.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(211 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p211_eq, Set.toFinset_insert,
    Set.toFinset_singleton] at hmap
  simpa [prime194_ramification, prime13_ramification, prime4_ramification,
    prime194_ne_prime13, prime194_ne_prime4, prime13_ne_prime4, mul_assoc] using hmap

/-- The same three primes as height-one spectrum points. -/
noncomputable def v194 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime194.1
  isPrime := prime194.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime194.2
noncomputable def v13 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime13.1
  isPrime := prime13.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime13.2
noncomputable def v4 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime4.1
  isPrime := prime4.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime4.2

/-- The induced relation in the genuine ordinary ideal class group, using
Mathlib's ideal-class map directly. -/
theorem mk0_prime194_mul_prime13_mul_prime4 :
    ClassGroup.mk0 ⟨prime194.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime194.2)⟩ *
    ClassGroup.mk0 ⟨prime13.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime13.2)⟩ *
    ClassGroup.mk0 ⟨prime4.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime4.2)⟩ = 1 := by
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime194.1 * prime13.1 * prime4.1).IsPrincipal
  rw [← scalar_p211_factorization]
  exact ⟨211, rfl⟩

/-- Additive `hA` shape for the scalar raw row: all three retained
coordinates have coefficient one and their sum vanishes. -/
theorem raw_row_133650_additive :
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime194.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime194.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime13.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime13.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime4.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime4.2)⟩) = 0 := by
  simp only [one_zsmul]
  change Additive.ofMul (ClassGroup.mk0 ⟨prime194.1, _⟩ *
    ClassGroup.mk0 ⟨prime13.1, _⟩ * ClassGroup.mk0 ⟨prime4.1, _⟩) = Additive.ofMul 1
  rw [mk0_prime194_mul_prime13_mul_prime4]

/-- The three raw columns in their literal raw-file order. -/
noncomputable def rawFibre211 : Fin 3 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![v194, v13, v4]

/-- Their zero-based positions and `r`-labels in `Columns.txt`. -/
def rawOriginalColumn211 : Fin 3 → Nat := ![48, 49, 50]
def rawTag211 : Fin 3 → Nat := ![19, 157, 200]

@[simp] lemma rawOriginalColumn211_apply : rawOriginalColumn211 = ![48, 49, 50] := rfl
@[simp] lemma rawTag211_apply : rawTag211 = ![19, 157, 200] := rfl

/-- The scalar row transported with both its finite index family and its raw
ordering retained; no unordered fibre permutation is hidden. -/
theorem raw_row_133650_family :
    (1 : ℤ) • Additive.ofMul (rawFibre211 0).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre211 1).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre211 2).classGroupMk = 0 := by
  simpa [rawFibre211, HeightOneSpectrum.classGroupMk, v194, v13, v4] using raw_row_133650_additive

#print axioms Elkies28.K28RawSegment211.rawEval_model_change
#print axioms Elkies28.K28RawSegment211.rawRoot19_is_root
#print axioms Elkies28.K28RawSegment211.rawRoot157_is_root
#print axioms Elkies28.K28RawSegment211.rawRoot200_is_root
#print axioms Elkies28.K28RawSegment211.not_p211_dvd_exponent
#print axioms Elkies28.K28RawSegment211.h_map_p211
#print axioms Elkies28.K28RawSegment211.primesOver_p211_eq
#print axioms Elkies28.K28RawSegment211.scalar_p211_factorization
#print axioms Elkies28.K28RawSegment211.mk0_prime194_mul_prime13_mul_prime4
#print axioms Elkies28.K28RawSegment211.raw_row_133650_additive
#print axioms Elkies28.K28RawSegment211.raw_row_133650_family

#print axioms Elkies28.K28RawSegment211.absNorm_prime194
#print axioms Elkies28.K28RawSegment211.absNorm_prime13
#print axioms Elkies28.K28RawSegment211.absNorm_prime4

end
end Elkies28.K28RawSegment211
