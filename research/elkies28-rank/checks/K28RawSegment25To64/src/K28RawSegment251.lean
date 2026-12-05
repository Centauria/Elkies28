/-
Actual retained factor-base columns 54--56, in literal raw-file order:
`251 r23`, `251 r103`, `251 r156`.  Their translated roots are
respectively 210, 136, 156.  All ideals belong to the genuine maximal
order `𝓞 K28Cubic.K`; the complete split fibre, e=f=1, absolute norms and
the scalar ordinary-class relation at zero-based row 133651 are proved.
No class-group generation or relation-rank assumption is used.
-/
import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawSegment251

noncomputable section

open Elkies28.K28PrimeThree

local instance : Fact (Nat.Prime 251) := ⟨by norm_num⟩

/-- The conductor exponent is coprime to 251, certified by the derivative norm. -/
theorem not_p251_dvd_exponent : ¬ 251 ∣ RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at h'

/-- Actual roots of the translated K28 cubic modulo 251. -/
def t210 : ℤ := 210
def t136 : ℤ := 136
def t156 : ℤ := 156

/-- The literal raw labels `r23`, `r103`, `r156` as residues modulo 251. -/
def rawRoot23 : ZMod 251 := 23
def rawRoot103 : ZMod 251 := 103
def rawRoot156 : ZMod 251 := 156

/-- Evaluation of the translated monic model modulo 251. -/
def hEval (t : ZMod 251) : ZMod 251 :=
  t ^ 3 + (K28Cubic.cubA : ZMod 251) * t + (K28Cubic.cubC : ZMod 251)

/-- Evaluation of the original, nonmonic raw model modulo 251. -/
def rawEval (r : ZMod 251) : ZMod 251 :=
  (K28Cubic.c1 : ZMod 251) * r ^ 3 + (K28Cubic.c2 : ZMod 251) * r ^ 2 +
    (K28Cubic.c3 : ZMod 251) * r + (K28Cubic.c4 : ZMod 251)

/-- The raw/translated model-change identity, valid directly modulo 251.
This is the finite-field version used by the root-labelled factor base. -/
lemma rawEval_model_change (r t : ZMod 251)
    (hrt : -((K28Cubic.c1 : ZMod 251) * r + (K28Cubic.k : ZMod 251)) = t) :
    (K28Cubic.c1 : ZMod 251) ^ 3 * rawEval r = -(K28Cubic.c1 : ZMod 251) * hEval t := by
  rw [← hrt]
  norm_num [rawEval, hEval, K28Cubic.c1, K28Cubic.c2, K28Cubic.c3, K28Cubic.c4,
    K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]
  ring

lemma rawRoot23_model_change :
    -((K28Cubic.c1 : ZMod 251) * rawRoot23 + (K28Cubic.k : ZMod 251)) = t210 := by
  decide
lemma rawRoot103_model_change :
    -((K28Cubic.c1 : ZMod 251) * rawRoot103 + (K28Cubic.k : ZMod 251)) = t136 := by
  decide
lemma rawRoot156_model_change :
    -((K28Cubic.c1 : ZMod 251) * rawRoot156 + (K28Cubic.k : ZMod 251)) = t156 := by
  decide

lemma hEval_t210 : hEval t210 = 0 := by
  decide
lemma hEval_t136 : hEval t136 = 0 := by
  decide
lemma hEval_t156 : hEval t156 = 0 := by
  decide

lemma c1_p251_ne_zero : (K28Cubic.c1 : ZMod 251) ≠ 0 := by
  decide

/-- The raw labels are actual roots of the original raw polynomial modulo 251. -/
theorem rawRoot23_is_root : rawEval rawRoot23 = 0 := by
  have h := rawEval_model_change rawRoot23 t210 rawRoot23_model_change
  rw [hEval_t210, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p251_ne_zero)
theorem rawRoot103_is_root : rawEval rawRoot103 = 0 := by
  have h := rawEval_model_change rawRoot103 t136 rawRoot103_model_change
  rw [hEval_t136, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p251_ne_zero)
theorem rawRoot156_is_root : rawEval rawRoot156 = 0 := by
  have h := rawEval_model_change rawRoot156 t156 rawRoot156_model_change
  rw [hEval_t156, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p251_ne_zero)

/-- Integral lifts of the three linear factors modulo 251. -/
def Q210 : ℤ[X] := X - C t210
def Q136 : ℤ[X] := X - C t136
def Q156 : ℤ[X] := X - C t156

lemma Q210_map : Q210.map (Int.castRingHom (ZMod 251)) = X - C (t210 : ZMod 251) := by
  simp [Q210]
lemma Q136_map : Q136.map (Int.castRingHom (ZMod 251)) = X - C (t136 : ZMod 251) := by
  simp [Q136]
lemma Q156_map : Q156.map (Int.castRingHom (ZMod 251)) = X - C (t156 : ZMod 251) := by
  simp [Q156]

/-- The full three-factor decomposition; its primes are the three retained
primes above 251 in the scalar raw row, in the literal raw-root order. -/
def p251Factors : Multiset ((ZMod 251)[X]) :=
  (X - C (t210 : ZMod 251)) ::ₘ (X - C (t136 : ZMod 251)) ::ₘ
    (X - C (t156 : ZMod 251)) ::ₘ 0

lemma h_map_p251 :
    K28Cubic.h.map (Int.castRingHom (ZMod 251)) = p251Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 251)) =
    (X - C (t210 : ZMod 251)) * ((X - C (t136 : ZMod 251)) *
      ((X - C (t156 : ZMod 251)) * 1))
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 251) K28Cubic.cubA = 208 by decide,
    show Int.castRingHom (ZMod 251) K28Cubic.cubC = 141 by decide]
  norm_num [t210, t136, t156]
  have hsum : (210 : ZMod 251) + 136 + 156 = 0 := by decide
  have hsumC : (C (210 : ZMod 251) : (ZMod 251)[X]) + C 136 + C 156 = 0 := by
    simpa only [C_add, C_0] using congrArg (C : ZMod 251 → (ZMod 251)[X]) hsum
  have hpair : (210 : ZMod 251) * 136 + 210 * 156 + 136 * 156 = 208 := by decide
  have hpairC : (C (210 : ZMod 251) : (ZMod 251)[X]) * C 136 + C 210 * C 156 +
      C 136 * C 156 = C 208 := by
    simpa only [C_add, C_mul] using congrArg (C : ZMod 251 → (ZMod 251)[X]) hpair
  have hprod : (210 : ZMod 251) * 136 * 156 = -141 := by decide
  have hprodC : (C (210 : ZMod 251) : (ZMod 251)[X]) * C 136 * C 156 = -C 141 := by
    simpa only [C_mul, C_neg] using congrArg (C : ZMod 251 → (ZMod 251)[X]) hprod
  linear_combination X ^ 2 * hsumC - X * hpairC + hprodC

lemma normalizedFactors_h_map_p251 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 251))) = p251Factors := by
  have hi : ∀ q ∈ p251Factors, Irreducible q := by
    intro q hq
    simp only [p251Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
  rw [h_map_p251, normalizedFactors_prod_eq p251Factors hi]
  simp only [p251Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t210 : ZMod 251)).normalize_eq_self,
    (monic_X_sub_C (t136 : ZMod 251)).normalize_eq_self,
    (monic_X_sub_C (t156 : ZMod 251)).normalize_eq_self]

lemma Q210_mem : Q210.map (Int.castRingHom (ZMod 251)) ∈
    RingOfIntegers.monicFactorsMod theta 251 := by
  change Q210.map (Int.castRingHom (ZMod 251)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 251)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p251]
  simp [p251Factors, Q210_map]

lemma Q136_mem : Q136.map (Int.castRingHom (ZMod 251)) ∈
    RingOfIntegers.monicFactorsMod theta 251 := by
  change Q136.map (Int.castRingHom (ZMod 251)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 251)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p251]
  simp [p251Factors, Q136_map]

lemma Q156_mem : Q156.map (Int.castRingHom (ZMod 251)) ∈
    RingOfIntegers.monicFactorsMod theta 251 := by
  change Q156.map (Int.castRingHom (ZMod 251)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 251)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p251]
  simp [p251Factors, Q156_map]

/-- Genuine prime ideals of the maximal order associated to the three roots. -/
noncomputable def prime210 : (Ideal.span {(251 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p251_dvd_exponent).symm ⟨Q210.map _, Q210_mem⟩
noncomputable def prime136 : (Ideal.span {(251 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p251_dvd_exponent).symm ⟨Q136.map _, Q136_mem⟩
noncomputable def prime156 : (Ideal.span {(251 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p251_dvd_exponent).symm ⟨Q156.map _, Q156_mem⟩

lemma prime210_eq_span : prime210.1 = Ideal.span
    {(251 : 𝓞 K28Cubic.K), aeval theta Q210} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p251_dvd_exponent Q210_mem
lemma prime136_eq_span : prime136.1 = Ideal.span
    {(251 : 𝓞 K28Cubic.K), aeval theta Q136} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p251_dvd_exponent Q136_mem
lemma prime156_eq_span : prime156.1 = Ideal.span
    {(251 : 𝓞 K28Cubic.K), aeval theta Q156} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p251_dvd_exponent Q156_mem

lemma hmap_p251_ne_zero : K28Cubic.h.map (Int.castRingHom (ZMod 251)) ≠ 0 :=
  (K28Cubic.h_monic.map _).ne_zero

lemma factors210_136_ne : (X - C (t210 : ZMod 251)) ≠ X - C (t136 : ZMod 251) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t210 : ZMod 251) = t136 := by simpa using h'
  exact (by decide : (t210 : ZMod 251) ≠ t136) he
lemma factors210_156_ne : (X - C (t210 : ZMod 251)) ≠ X - C (t156 : ZMod 251) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t210 : ZMod 251) = t156 := by simpa using h'
  exact (by decide : (t210 : ZMod 251) ≠ t156) he
lemma factors136_156_ne : (X - C (t136 : ZMod 251)) ≠ X - C (t156 : ZMod 251) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t136 : ZMod 251) = t156 := by simpa using h'
  exact (by decide : (t136 : ZMod 251) ≠ t156) he

lemma root210_ne_root136 : (t210 : ZMod 251) ≠ t136 := by decide
lemma root210_ne_root156 : (t210 : ZMod 251) ≠ t156 := by decide
lemma root136_ne_root156 : (t136 : ZMod 251) ≠ t156 := by decide

lemma prime210_ramification : prime210.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime210]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p251_dvd_exponent Q210_mem, minpoly_theta, Q210_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p251, (monic_X_sub_C (t210 : ZMod 251)).normalize_eq_self]
  simp only [p251Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne factors210_136_ne,
    Multiset.count_cons_of_ne factors210_156_ne, Multiset.count_zero]

lemma prime136_ramification : prime136.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime136]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p251_dvd_exponent Q136_mem, minpoly_theta, Q136_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p251, (monic_X_sub_C (t136 : ZMod 251)).normalize_eq_self]
  simp only [p251Factors]
  rw [Multiset.count_cons_of_ne factors210_136_ne.symm, Multiset.count_cons_self,
    Multiset.count_cons_of_ne factors136_156_ne, Multiset.count_zero]

lemma prime156_ramification : prime156.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime156]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p251_dvd_exponent Q156_mem, minpoly_theta, Q156_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p251, (monic_X_sub_C (t156 : ZMod 251)).normalize_eq_self]
  simp only [p251Factors]
  rw [Multiset.count_cons_of_ne factors210_156_ne.symm,
    Multiset.count_cons_of_ne factors136_156_ne.symm, Multiset.count_cons_self,
    Multiset.count_zero]

lemma prime210_inertia : prime210.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime210]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p251_dvd_exponent Q210_mem, Q210_map, natDegree_X_sub_C]
lemma prime136_inertia : prime136.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime136]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p251_dvd_exponent Q136_mem, Q136_map, natDegree_X_sub_C]
lemma prime156_inertia : prime156.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime156]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p251_dvd_exponent Q156_mem, Q156_map, natDegree_X_sub_C]

/-- The three displayed ideals exhaust the fibre above 251. -/
lemma primesOver_p251_eq :
    (Ideal.span {(251 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {prime210.1, prime136.1, prime156.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(251 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p251_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p251_dvd_exponent P' : (ZMod 251)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map
          (Int.castRingHom (ZMod 251)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p251] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p251_dvd_exponent P' : (ZMod 251)[X]) =
          X - C (t210 : ZMod 251) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p251_dvd_exponent P' : (ZMod 251)[X]) = X - C (t136 : ZMod 251) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p251_dvd_exponent P' : (ZMod 251)[X]) = X - C (t156 : ZMod 251) := by
      simpa [p251Factors] using hf
    rcases hf' with h17 | h19 | h21
    · have hs : P' = prime210 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p251_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime210, Q210_map] using h17
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = prime136 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p251_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime136, Q136_map] using h19
      exact Or.inr (Or.inl (congrArg Subtype.val hs))
    · have hs : P' = prime156 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p251_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime156, Q156_map] using h21
      exact Or.inr (Or.inr (congrArg Subtype.val hs))
  · intro hP
    rcases hP with rfl | hP
    · exact prime210.2
    rcases hP with rfl | hP
    · exact prime136.2
    subst P
    exact prime156.2

lemma prime210_ne_prime136 : prime210.1 ≠ prime136.1 := by
  intro h
  have hs : prime210 = prime136 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(251 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p251_dvd_exponent z : (ZMod 251)[X])) hs
  have he' : Q210.map (Int.castRingHom (ZMod 251)) = Q136.map (Int.castRingHom (ZMod 251)) := by
    simpa [prime210, prime136] using he
  rw [Q210_map, Q136_map] at he'
  exact factors210_136_ne he'
lemma prime210_ne_prime156 : prime210.1 ≠ prime156.1 := by
  intro h
  have hs : prime210 = prime156 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(251 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p251_dvd_exponent z : (ZMod 251)[X])) hs
  have he' : Q210.map (Int.castRingHom (ZMod 251)) = Q156.map (Int.castRingHom (ZMod 251)) := by
    simpa [prime210, prime156] using he
  rw [Q210_map, Q156_map] at he'
  exact factors210_156_ne he'
lemma prime136_ne_prime156 : prime136.1 ≠ prime156.1 := by
  intro h
  have hs : prime136 = prime156 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(251 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p251_dvd_exponent z : (ZMod 251)[X])) hs
  have he' : Q136.map (Int.castRingHom (ZMod 251)) = Q156.map (Int.castRingHom (ZMod 251)) := by
    simpa [prime136, prime156] using he
  rw [Q136_map, Q156_map] at he'
  exact factors136_156_ne he'

lemma absNorm_prime210 : prime210.1.absNorm = 251 := by
  letI : prime210.1.LiesOver (Ideal.span {(251 : ℤ)}) := prime210.2.2
  have h := Ideal.pow_inertiaDeg (251 : ℕ) prime210.1
  rw [prime210_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime136 : prime136.1.absNorm = 251 := by
  letI : prime136.1.LiesOver (Ideal.span {(251 : ℤ)}) := prime136.2.2
  have h := Ideal.pow_inertiaDeg (251 : ℕ) prime136.1
  rw [prime136_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime156 : prime156.1.absNorm = 251 := by
  letI : prime156.1.LiesOver (Ideal.span {(251 : ℤ)}) := prime156.2.2
  have h := Ideal.pow_inertiaDeg (251 : ℕ) prime156.1
  rw [prime156_inertia, pow_one] at h
  exact h.symm

local instance span_p251_isMaximal : (Ideal.span {(251 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (251 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (251 : ℤ))).isMaximal (by simp)

/-- The literal ideal identity behind raw relation row 133651. -/
theorem scalar_p251_factorization :
    Ideal.span {(251 : 𝓞 K28Cubic.K)} = prime210.1 * prime136.1 * prime156.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(251 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p251_eq, Set.toFinset_insert,
    Set.toFinset_singleton] at hmap
  simpa [prime210_ramification, prime136_ramification, prime156_ramification,
    prime210_ne_prime136, prime210_ne_prime156, prime136_ne_prime156, mul_assoc] using hmap

/-- The same three primes as height-one spectrum points. -/
noncomputable def v210 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime210.1
  isPrime := prime210.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime210.2
noncomputable def v136 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime136.1
  isPrime := prime136.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime136.2
noncomputable def v156 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime156.1
  isPrime := prime156.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime156.2

/-- The induced relation in the genuine ordinary ideal class group, using
Mathlib's ideal-class map directly. -/
theorem mk0_prime210_mul_prime136_mul_prime156 :
    ClassGroup.mk0 ⟨prime210.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime210.2)⟩ *
    ClassGroup.mk0 ⟨prime136.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime136.2)⟩ *
    ClassGroup.mk0 ⟨prime156.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime156.2)⟩ = 1 := by
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime210.1 * prime136.1 * prime156.1).IsPrincipal
  rw [← scalar_p251_factorization]
  exact ⟨251, rfl⟩

/-- Additive `hA` shape for the scalar raw row: all three retained
coordinates have coefficient one and their sum vanishes. -/
theorem raw_row_133651_additive :
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime210.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime210.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime136.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime136.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime156.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime156.2)⟩) = 0 := by
  simp only [one_zsmul]
  change Additive.ofMul (ClassGroup.mk0 ⟨prime210.1, _⟩ *
    ClassGroup.mk0 ⟨prime136.1, _⟩ * ClassGroup.mk0 ⟨prime156.1, _⟩) = Additive.ofMul 1
  rw [mk0_prime210_mul_prime136_mul_prime156]

/-- The three raw columns in their literal raw-file order. -/
noncomputable def rawFibre251 : Fin 3 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![v210, v136, v156]

/-- Their zero-based positions and `r`-labels in `Columns.txt`. -/
def rawOriginalColumn251 : Fin 3 → Nat := ![54, 55, 56]
def rawTag251 : Fin 3 → Nat := ![23, 103, 156]

@[simp] lemma rawOriginalColumn251_apply : rawOriginalColumn251 = ![54, 55, 56] := rfl
@[simp] lemma rawTag251_apply : rawTag251 = ![23, 103, 156] := rfl

/-- The scalar row transported with both its finite index family and its raw
ordering retained; no unordered fibre permutation is hidden. -/
theorem raw_row_133651_family :
    (1 : ℤ) • Additive.ofMul (rawFibre251 0).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre251 1).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre251 2).classGroupMk = 0 := by
  simpa [rawFibre251, HeightOneSpectrum.classGroupMk, v210, v136, v156] using raw_row_133651_additive

#print axioms Elkies28.K28RawSegment251.rawEval_model_change
#print axioms Elkies28.K28RawSegment251.rawRoot23_is_root
#print axioms Elkies28.K28RawSegment251.rawRoot103_is_root
#print axioms Elkies28.K28RawSegment251.rawRoot156_is_root
#print axioms Elkies28.K28RawSegment251.not_p251_dvd_exponent
#print axioms Elkies28.K28RawSegment251.h_map_p251
#print axioms Elkies28.K28RawSegment251.primesOver_p251_eq
#print axioms Elkies28.K28RawSegment251.scalar_p251_factorization
#print axioms Elkies28.K28RawSegment251.mk0_prime210_mul_prime136_mul_prime156
#print axioms Elkies28.K28RawSegment251.raw_row_133651_additive
#print axioms Elkies28.K28RawSegment251.raw_row_133651_family

#print axioms Elkies28.K28RawSegment251.absNorm_prime210
#print axioms Elkies28.K28RawSegment251.absNorm_prime136
#print axioms Elkies28.K28RawSegment251.absNorm_prime156

end
end Elkies28.K28RawSegment251
