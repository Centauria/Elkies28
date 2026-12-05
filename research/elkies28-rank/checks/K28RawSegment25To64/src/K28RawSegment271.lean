/-
Actual retained factor-base columns 62--64, in literal raw-file order:
`271 r16`, `271 r133`, `271 r155`.  Their translated roots are
respectively 85, 177, 9.  All ideals belong to the genuine maximal
order `𝓞 K28Cubic.K`; the complete split fibre, e=f=1, absolute norms and
the scalar ordinary-class relation at zero-based row 133653 are proved.
No class-group generation or relation-rank assumption is used.
-/
import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawSegment271

noncomputable section

open Elkies28.K28PrimeThree

local instance : Fact (Nat.Prime 271) := ⟨by norm_num⟩

/-- The conductor exponent is coprime to 271, certified by the derivative norm. -/
theorem not_p271_dvd_exponent : ¬ 271 ∣ RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at h'

/-- Actual roots of the translated K28 cubic modulo 271. -/
def t85 : ℤ := 85
def t177 : ℤ := 177
def t9 : ℤ := 9

/-- The literal raw labels `r16`, `r133`, `r155` as residues modulo 271. -/
def rawRoot16 : ZMod 271 := 16
def rawRoot133 : ZMod 271 := 133
def rawRoot155 : ZMod 271 := 155

/-- Evaluation of the translated monic model modulo 271. -/
def hEval (t : ZMod 271) : ZMod 271 :=
  t ^ 3 + (K28Cubic.cubA : ZMod 271) * t + (K28Cubic.cubC : ZMod 271)

/-- Evaluation of the original, nonmonic raw model modulo 271. -/
def rawEval (r : ZMod 271) : ZMod 271 :=
  (K28Cubic.c1 : ZMod 271) * r ^ 3 + (K28Cubic.c2 : ZMod 271) * r ^ 2 +
    (K28Cubic.c3 : ZMod 271) * r + (K28Cubic.c4 : ZMod 271)

/-- The raw/translated model-change identity, valid directly modulo 271.
This is the finite-field version used by the root-labelled factor base. -/
lemma rawEval_model_change (r t : ZMod 271)
    (hrt : -((K28Cubic.c1 : ZMod 271) * r + (K28Cubic.k : ZMod 271)) = t) :
    (K28Cubic.c1 : ZMod 271) ^ 3 * rawEval r = -(K28Cubic.c1 : ZMod 271) * hEval t := by
  rw [← hrt]
  norm_num [rawEval, hEval, K28Cubic.c1, K28Cubic.c2, K28Cubic.c3, K28Cubic.c4,
    K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]
  ring

lemma rawRoot16_model_change :
    -((K28Cubic.c1 : ZMod 271) * rawRoot16 + (K28Cubic.k : ZMod 271)) = t85 := by
  decide
lemma rawRoot133_model_change :
    -((K28Cubic.c1 : ZMod 271) * rawRoot133 + (K28Cubic.k : ZMod 271)) = t177 := by
  decide
lemma rawRoot155_model_change :
    -((K28Cubic.c1 : ZMod 271) * rawRoot155 + (K28Cubic.k : ZMod 271)) = t9 := by
  decide

lemma hEval_t85 : hEval t85 = 0 := by
  decide
lemma hEval_t177 : hEval t177 = 0 := by
  decide
lemma hEval_t9 : hEval t9 = 0 := by
  decide

lemma c1_p271_ne_zero : (K28Cubic.c1 : ZMod 271) ≠ 0 := by
  decide

/-- The raw labels are actual roots of the original raw polynomial modulo 271. -/
theorem rawRoot16_is_root : rawEval rawRoot16 = 0 := by
  have h := rawEval_model_change rawRoot16 t85 rawRoot16_model_change
  rw [hEval_t85, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p271_ne_zero)
theorem rawRoot133_is_root : rawEval rawRoot133 = 0 := by
  have h := rawEval_model_change rawRoot133 t177 rawRoot133_model_change
  rw [hEval_t177, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p271_ne_zero)
theorem rawRoot155_is_root : rawEval rawRoot155 = 0 := by
  have h := rawEval_model_change rawRoot155 t9 rawRoot155_model_change
  rw [hEval_t9, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p271_ne_zero)

/-- Integral lifts of the three linear factors modulo 271. -/
def Q85 : ℤ[X] := X - C t85
def Q177 : ℤ[X] := X - C t177
def Q9 : ℤ[X] := X - C t9

lemma Q85_map : Q85.map (Int.castRingHom (ZMod 271)) = X - C (t85 : ZMod 271) := by
  simp [Q85]
lemma Q177_map : Q177.map (Int.castRingHom (ZMod 271)) = X - C (t177 : ZMod 271) := by
  simp [Q177]
lemma Q9_map : Q9.map (Int.castRingHom (ZMod 271)) = X - C (t9 : ZMod 271) := by
  simp [Q9]

/-- The full three-factor decomposition; its primes are the three retained
primes above 271 in the scalar raw row, in the literal raw-root order. -/
def p271Factors : Multiset ((ZMod 271)[X]) :=
  (X - C (t85 : ZMod 271)) ::ₘ (X - C (t177 : ZMod 271)) ::ₘ
    (X - C (t9 : ZMod 271)) ::ₘ 0

lemma h_map_p271 :
    K28Cubic.h.map (Int.castRingHom (ZMod 271)) = p271Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 271)) =
    (X - C (t85 : ZMod 271)) * ((X - C (t177 : ZMod 271)) *
      ((X - C (t9 : ZMod 271)) * 1))
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 271) K28Cubic.cubA = 59 by decide,
    show Int.castRingHom (ZMod 271) K28Cubic.cubC = 95 by decide]
  norm_num [t85, t177, t9]
  have hsum : (85 : ZMod 271) + 177 + 9 = 0 := by decide
  have hsumC : (C (85 : ZMod 271) : (ZMod 271)[X]) + C 177 + C 9 = 0 := by
    simpa only [C_add, C_0] using congrArg (C : ZMod 271 → (ZMod 271)[X]) hsum
  have hpair : (85 : ZMod 271) * 177 + 85 * 9 + 177 * 9 = 59 := by decide
  have hpairC : (C (85 : ZMod 271) : (ZMod 271)[X]) * C 177 + C 85 * C 9 +
      C 177 * C 9 = C 59 := by
    simpa only [C_add, C_mul] using congrArg (C : ZMod 271 → (ZMod 271)[X]) hpair
  have hprod : (85 : ZMod 271) * 177 * 9 = -95 := by decide
  have hprodC : (C (85 : ZMod 271) : (ZMod 271)[X]) * C 177 * C 9 = -C 95 := by
    simpa only [C_mul, C_neg] using congrArg (C : ZMod 271 → (ZMod 271)[X]) hprod
  linear_combination X ^ 2 * hsumC - X * hpairC + hprodC

lemma normalizedFactors_h_map_p271 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 271))) = p271Factors := by
  have hi : ∀ q ∈ p271Factors, Irreducible q := by
    intro q hq
    simp only [p271Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
  rw [h_map_p271, normalizedFactors_prod_eq p271Factors hi]
  simp only [p271Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t85 : ZMod 271)).normalize_eq_self,
    (monic_X_sub_C (t177 : ZMod 271)).normalize_eq_self,
    (monic_X_sub_C (t9 : ZMod 271)).normalize_eq_self]

lemma Q85_mem : Q85.map (Int.castRingHom (ZMod 271)) ∈
    RingOfIntegers.monicFactorsMod theta 271 := by
  change Q85.map (Int.castRingHom (ZMod 271)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 271)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p271]
  simp [p271Factors, Q85_map]

lemma Q177_mem : Q177.map (Int.castRingHom (ZMod 271)) ∈
    RingOfIntegers.monicFactorsMod theta 271 := by
  change Q177.map (Int.castRingHom (ZMod 271)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 271)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p271]
  simp [p271Factors, Q177_map]

lemma Q9_mem : Q9.map (Int.castRingHom (ZMod 271)) ∈
    RingOfIntegers.monicFactorsMod theta 271 := by
  change Q9.map (Int.castRingHom (ZMod 271)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 271)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p271]
  simp [p271Factors, Q9_map]

/-- Genuine prime ideals of the maximal order associated to the three roots. -/
noncomputable def prime85 : (Ideal.span {(271 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p271_dvd_exponent).symm ⟨Q85.map _, Q85_mem⟩
noncomputable def prime177 : (Ideal.span {(271 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p271_dvd_exponent).symm ⟨Q177.map _, Q177_mem⟩
noncomputable def prime9 : (Ideal.span {(271 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p271_dvd_exponent).symm ⟨Q9.map _, Q9_mem⟩

lemma prime85_eq_span : prime85.1 = Ideal.span
    {(271 : 𝓞 K28Cubic.K), aeval theta Q85} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p271_dvd_exponent Q85_mem
lemma prime177_eq_span : prime177.1 = Ideal.span
    {(271 : 𝓞 K28Cubic.K), aeval theta Q177} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p271_dvd_exponent Q177_mem
lemma prime9_eq_span : prime9.1 = Ideal.span
    {(271 : 𝓞 K28Cubic.K), aeval theta Q9} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p271_dvd_exponent Q9_mem

lemma hmap_p271_ne_zero : K28Cubic.h.map (Int.castRingHom (ZMod 271)) ≠ 0 :=
  (K28Cubic.h_monic.map _).ne_zero

lemma factors85_177_ne : (X - C (t85 : ZMod 271)) ≠ X - C (t177 : ZMod 271) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t85 : ZMod 271) = t177 := by simpa using h'
  exact (by decide : (t85 : ZMod 271) ≠ t177) he
lemma factors85_9_ne : (X - C (t85 : ZMod 271)) ≠ X - C (t9 : ZMod 271) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t85 : ZMod 271) = t9 := by simpa using h'
  exact (by decide : (t85 : ZMod 271) ≠ t9) he
lemma factors177_9_ne : (X - C (t177 : ZMod 271)) ≠ X - C (t9 : ZMod 271) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t177 : ZMod 271) = t9 := by simpa using h'
  exact (by decide : (t177 : ZMod 271) ≠ t9) he

lemma root85_ne_root177 : (t85 : ZMod 271) ≠ t177 := by decide
lemma root85_ne_root9 : (t85 : ZMod 271) ≠ t9 := by decide
lemma root177_ne_root9 : (t177 : ZMod 271) ≠ t9 := by decide

lemma prime85_ramification : prime85.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime85]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p271_dvd_exponent Q85_mem, minpoly_theta, Q85_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p271, (monic_X_sub_C (t85 : ZMod 271)).normalize_eq_self]
  simp only [p271Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne factors85_177_ne,
    Multiset.count_cons_of_ne factors85_9_ne, Multiset.count_zero]

lemma prime177_ramification : prime177.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime177]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p271_dvd_exponent Q177_mem, minpoly_theta, Q177_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p271, (monic_X_sub_C (t177 : ZMod 271)).normalize_eq_self]
  simp only [p271Factors]
  rw [Multiset.count_cons_of_ne factors85_177_ne.symm, Multiset.count_cons_self,
    Multiset.count_cons_of_ne factors177_9_ne, Multiset.count_zero]

lemma prime9_ramification : prime9.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime9]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p271_dvd_exponent Q9_mem, minpoly_theta, Q9_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p271, (monic_X_sub_C (t9 : ZMod 271)).normalize_eq_self]
  simp only [p271Factors]
  rw [Multiset.count_cons_of_ne factors85_9_ne.symm,
    Multiset.count_cons_of_ne factors177_9_ne.symm, Multiset.count_cons_self,
    Multiset.count_zero]

lemma prime85_inertia : prime85.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime85]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p271_dvd_exponent Q85_mem, Q85_map, natDegree_X_sub_C]
lemma prime177_inertia : prime177.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime177]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p271_dvd_exponent Q177_mem, Q177_map, natDegree_X_sub_C]
lemma prime9_inertia : prime9.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime9]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p271_dvd_exponent Q9_mem, Q9_map, natDegree_X_sub_C]

/-- The three displayed ideals exhaust the fibre above 271. -/
lemma primesOver_p271_eq :
    (Ideal.span {(271 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {prime85.1, prime177.1, prime9.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(271 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p271_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p271_dvd_exponent P' : (ZMod 271)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map
          (Int.castRingHom (ZMod 271)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p271] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p271_dvd_exponent P' : (ZMod 271)[X]) =
          X - C (t85 : ZMod 271) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p271_dvd_exponent P' : (ZMod 271)[X]) = X - C (t177 : ZMod 271) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p271_dvd_exponent P' : (ZMod 271)[X]) = X - C (t9 : ZMod 271) := by
      simpa [p271Factors] using hf
    rcases hf' with h17 | h19 | h21
    · have hs : P' = prime85 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p271_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime85, Q85_map] using h17
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = prime177 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p271_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime177, Q177_map] using h19
      exact Or.inr (Or.inl (congrArg Subtype.val hs))
    · have hs : P' = prime9 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p271_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime9, Q9_map] using h21
      exact Or.inr (Or.inr (congrArg Subtype.val hs))
  · intro hP
    rcases hP with rfl | hP
    · exact prime85.2
    rcases hP with rfl | hP
    · exact prime177.2
    subst P
    exact prime9.2

lemma prime85_ne_prime177 : prime85.1 ≠ prime177.1 := by
  intro h
  have hs : prime85 = prime177 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(271 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p271_dvd_exponent z : (ZMod 271)[X])) hs
  have he' : Q85.map (Int.castRingHom (ZMod 271)) = Q177.map (Int.castRingHom (ZMod 271)) := by
    simpa [prime85, prime177] using he
  rw [Q85_map, Q177_map] at he'
  exact factors85_177_ne he'
lemma prime85_ne_prime9 : prime85.1 ≠ prime9.1 := by
  intro h
  have hs : prime85 = prime9 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(271 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p271_dvd_exponent z : (ZMod 271)[X])) hs
  have he' : Q85.map (Int.castRingHom (ZMod 271)) = Q9.map (Int.castRingHom (ZMod 271)) := by
    simpa [prime85, prime9] using he
  rw [Q85_map, Q9_map] at he'
  exact factors85_9_ne he'
lemma prime177_ne_prime9 : prime177.1 ≠ prime9.1 := by
  intro h
  have hs : prime177 = prime9 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(271 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p271_dvd_exponent z : (ZMod 271)[X])) hs
  have he' : Q177.map (Int.castRingHom (ZMod 271)) = Q9.map (Int.castRingHom (ZMod 271)) := by
    simpa [prime177, prime9] using he
  rw [Q177_map, Q9_map] at he'
  exact factors177_9_ne he'

lemma absNorm_prime85 : prime85.1.absNorm = 271 := by
  letI : prime85.1.LiesOver (Ideal.span {(271 : ℤ)}) := prime85.2.2
  have h := Ideal.pow_inertiaDeg (271 : ℕ) prime85.1
  rw [prime85_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime177 : prime177.1.absNorm = 271 := by
  letI : prime177.1.LiesOver (Ideal.span {(271 : ℤ)}) := prime177.2.2
  have h := Ideal.pow_inertiaDeg (271 : ℕ) prime177.1
  rw [prime177_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime9 : prime9.1.absNorm = 271 := by
  letI : prime9.1.LiesOver (Ideal.span {(271 : ℤ)}) := prime9.2.2
  have h := Ideal.pow_inertiaDeg (271 : ℕ) prime9.1
  rw [prime9_inertia, pow_one] at h
  exact h.symm

local instance span_p271_isMaximal : (Ideal.span {(271 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (271 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (271 : ℤ))).isMaximal (by simp)

/-- The literal ideal identity behind raw relation row 133653. -/
theorem scalar_p271_factorization :
    Ideal.span {(271 : 𝓞 K28Cubic.K)} = prime85.1 * prime177.1 * prime9.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(271 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p271_eq, Set.toFinset_insert,
    Set.toFinset_singleton] at hmap
  simpa [prime85_ramification, prime177_ramification, prime9_ramification,
    prime85_ne_prime177, prime85_ne_prime9, prime177_ne_prime9, mul_assoc] using hmap

/-- The same three primes as height-one spectrum points. -/
noncomputable def v85 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime85.1
  isPrime := prime85.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime85.2
noncomputable def v177 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime177.1
  isPrime := prime177.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime177.2
noncomputable def v9 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime9.1
  isPrime := prime9.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime9.2

/-- The induced relation in the genuine ordinary ideal class group, using
Mathlib's ideal-class map directly. -/
theorem mk0_prime85_mul_prime177_mul_prime9 :
    ClassGroup.mk0 ⟨prime85.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime85.2)⟩ *
    ClassGroup.mk0 ⟨prime177.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime177.2)⟩ *
    ClassGroup.mk0 ⟨prime9.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime9.2)⟩ = 1 := by
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime85.1 * prime177.1 * prime9.1).IsPrincipal
  rw [← scalar_p271_factorization]
  exact ⟨271, rfl⟩

/-- Additive `hA` shape for the scalar raw row: all three retained
coordinates have coefficient one and their sum vanishes. -/
theorem raw_row_133653_additive :
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime85.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime85.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime177.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime177.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime9.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime9.2)⟩) = 0 := by
  simp only [one_zsmul]
  change Additive.ofMul (ClassGroup.mk0 ⟨prime85.1, _⟩ *
    ClassGroup.mk0 ⟨prime177.1, _⟩ * ClassGroup.mk0 ⟨prime9.1, _⟩) = Additive.ofMul 1
  rw [mk0_prime85_mul_prime177_mul_prime9]

/-- The three raw columns in their literal raw-file order. -/
noncomputable def rawFibre271 : Fin 3 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![v85, v177, v9]

/-- Their zero-based positions and `r`-labels in `Columns.txt`. -/
def rawOriginalColumn271 : Fin 3 → Nat := ![62, 63, 64]
def rawTag271 : Fin 3 → Nat := ![16, 133, 155]

@[simp] lemma rawOriginalColumn271_apply : rawOriginalColumn271 = ![62, 63, 64] := rfl
@[simp] lemma rawTag271_apply : rawTag271 = ![16, 133, 155] := rfl

/-- The scalar row transported with both its finite index family and its raw
ordering retained; no unordered fibre permutation is hidden. -/
theorem raw_row_133653_family :
    (1 : ℤ) • Additive.ofMul (rawFibre271 0).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre271 1).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre271 2).classGroupMk = 0 := by
  simpa [rawFibre271, HeightOneSpectrum.classGroupMk, v85, v177, v9] using raw_row_133653_additive

#print axioms Elkies28.K28RawSegment271.rawEval_model_change
#print axioms Elkies28.K28RawSegment271.rawRoot16_is_root
#print axioms Elkies28.K28RawSegment271.rawRoot133_is_root
#print axioms Elkies28.K28RawSegment271.rawRoot155_is_root
#print axioms Elkies28.K28RawSegment271.not_p271_dvd_exponent
#print axioms Elkies28.K28RawSegment271.h_map_p271
#print axioms Elkies28.K28RawSegment271.primesOver_p271_eq
#print axioms Elkies28.K28RawSegment271.scalar_p271_factorization
#print axioms Elkies28.K28RawSegment271.mk0_prime85_mul_prime177_mul_prime9
#print axioms Elkies28.K28RawSegment271.raw_row_133653_additive
#print axioms Elkies28.K28RawSegment271.raw_row_133653_family

#print axioms Elkies28.K28RawSegment271.absNorm_prime85
#print axioms Elkies28.K28RawSegment271.absNorm_prime177
#print axioms Elkies28.K28RawSegment271.absNorm_prime9

end
end Elkies28.K28RawSegment271
