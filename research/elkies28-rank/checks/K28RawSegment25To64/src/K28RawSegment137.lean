/-
Actual retained factor-base columns 38--40, in literal raw-file order:
`137 r49`, `137 r102`, `137 r129`.  Their translated roots are
respectively 130, 23, 121.  All ideals belong to the genuine maximal
order `𝓞 K28Cubic.K`; the complete split fibre, e=f=1, absolute norms and
the scalar ordinary-class relation at zero-based row 133649 are proved.
No class-group generation or relation-rank assumption is used.
-/
import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawSegment137

noncomputable section

open Elkies28.K28PrimeThree

local instance : Fact (Nat.Prime 137) := ⟨by norm_num⟩

/-- The conductor exponent is coprime to 137, certified by the derivative norm. -/
theorem not_p137_dvd_exponent : ¬ 137 ∣ RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at h'

/-- Actual roots of the translated K28 cubic modulo 137. -/
def t130 : ℤ := 130
def t23 : ℤ := 23
def t121 : ℤ := 121

/-- The literal raw labels `r49`, `r102`, `r129` as residues modulo 137. -/
def rawRoot49 : ZMod 137 := 49
def rawRoot102 : ZMod 137 := 102
def rawRoot129 : ZMod 137 := 129

/-- Evaluation of the translated monic model modulo 137. -/
def hEval (t : ZMod 137) : ZMod 137 :=
  t ^ 3 + (K28Cubic.cubA : ZMod 137) * t + (K28Cubic.cubC : ZMod 137)

/-- Evaluation of the original, nonmonic raw model modulo 137. -/
def rawEval (r : ZMod 137) : ZMod 137 :=
  (K28Cubic.c1 : ZMod 137) * r ^ 3 + (K28Cubic.c2 : ZMod 137) * r ^ 2 +
    (K28Cubic.c3 : ZMod 137) * r + (K28Cubic.c4 : ZMod 137)

/-- The raw/translated model-change identity, valid directly modulo 137.
This is the finite-field version used by the root-labelled factor base. -/
lemma rawEval_model_change (r t : ZMod 137)
    (hrt : -((K28Cubic.c1 : ZMod 137) * r + (K28Cubic.k : ZMod 137)) = t) :
    (K28Cubic.c1 : ZMod 137) ^ 3 * rawEval r = -(K28Cubic.c1 : ZMod 137) * hEval t := by
  rw [← hrt]
  norm_num [rawEval, hEval, K28Cubic.c1, K28Cubic.c2, K28Cubic.c3, K28Cubic.c4,
    K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]
  ring

lemma rawRoot49_model_change :
    -((K28Cubic.c1 : ZMod 137) * rawRoot49 + (K28Cubic.k : ZMod 137)) = t130 := by
  decide
lemma rawRoot102_model_change :
    -((K28Cubic.c1 : ZMod 137) * rawRoot102 + (K28Cubic.k : ZMod 137)) = t23 := by
  decide
lemma rawRoot129_model_change :
    -((K28Cubic.c1 : ZMod 137) * rawRoot129 + (K28Cubic.k : ZMod 137)) = t121 := by
  decide

lemma hEval_t130 : hEval t130 = 0 := by
  decide
lemma hEval_t23 : hEval t23 = 0 := by
  decide
lemma hEval_t121 : hEval t121 = 0 := by
  decide

lemma c1_p137_ne_zero : (K28Cubic.c1 : ZMod 137) ≠ 0 := by
  decide

/-- The raw labels are actual roots of the original raw polynomial modulo 137. -/
theorem rawRoot49_is_root : rawEval rawRoot49 = 0 := by
  have h := rawEval_model_change rawRoot49 t130 rawRoot49_model_change
  rw [hEval_t130, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p137_ne_zero)
theorem rawRoot102_is_root : rawEval rawRoot102 = 0 := by
  have h := rawEval_model_change rawRoot102 t23 rawRoot102_model_change
  rw [hEval_t23, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p137_ne_zero)
theorem rawRoot129_is_root : rawEval rawRoot129 = 0 := by
  have h := rawEval_model_change rawRoot129 t121 rawRoot129_model_change
  rw [hEval_t121, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p137_ne_zero)

/-- Integral lifts of the three linear factors modulo 137. -/
def Q130 : ℤ[X] := X - C t130
def Q23 : ℤ[X] := X - C t23
def Q121 : ℤ[X] := X - C t121

lemma Q130_map : Q130.map (Int.castRingHom (ZMod 137)) = X - C (t130 : ZMod 137) := by
  simp [Q130]
lemma Q23_map : Q23.map (Int.castRingHom (ZMod 137)) = X - C (t23 : ZMod 137) := by
  simp [Q23]
lemma Q121_map : Q121.map (Int.castRingHom (ZMod 137)) = X - C (t121 : ZMod 137) := by
  simp [Q121]

/-- The full three-factor decomposition; its primes are the three retained
primes above 137 in the scalar raw row, in the literal raw-root order. -/
def p137Factors : Multiset ((ZMod 137)[X]) :=
  (X - C (t130 : ZMod 137)) ::ₘ (X - C (t23 : ZMod 137)) ::ₘ
    (X - C (t121 : ZMod 137)) ::ₘ 0

lemma h_map_p137 :
    K28Cubic.h.map (Int.castRingHom (ZMod 137)) = p137Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 137)) =
    (X - C (t130 : ZMod 137)) * ((X - C (t23 : ZMod 137)) *
      ((X - C (t121 : ZMod 137)) * 1))
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 137) K28Cubic.cubA = 131 by decide,
    show Int.castRingHom (ZMod 137) K28Cubic.cubC = 27 by decide]
  norm_num [t130, t23, t121]
  have hsum : (130 : ZMod 137) + 23 + 121 = 0 := by decide
  have hsumC : (C (130 : ZMod 137) : (ZMod 137)[X]) + C 23 + C 121 = 0 := by
    simpa only [C_add, C_0] using congrArg (C : ZMod 137 → (ZMod 137)[X]) hsum
  have hpair : (130 : ZMod 137) * 23 + 130 * 121 + 23 * 121 = 131 := by decide
  have hpairC : (C (130 : ZMod 137) : (ZMod 137)[X]) * C 23 + C 130 * C 121 +
      C 23 * C 121 = C 131 := by
    simpa only [C_add, C_mul] using congrArg (C : ZMod 137 → (ZMod 137)[X]) hpair
  have hprod : (130 : ZMod 137) * 23 * 121 = -27 := by decide
  have hprodC : (C (130 : ZMod 137) : (ZMod 137)[X]) * C 23 * C 121 = -C 27 := by
    simpa only [C_mul, C_neg] using congrArg (C : ZMod 137 → (ZMod 137)[X]) hprod
  linear_combination X ^ 2 * hsumC - X * hpairC + hprodC

lemma normalizedFactors_h_map_p137 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 137))) = p137Factors := by
  have hi : ∀ q ∈ p137Factors, Irreducible q := by
    intro q hq
    simp only [p137Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
  rw [h_map_p137, normalizedFactors_prod_eq p137Factors hi]
  simp only [p137Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t130 : ZMod 137)).normalize_eq_self,
    (monic_X_sub_C (t23 : ZMod 137)).normalize_eq_self,
    (monic_X_sub_C (t121 : ZMod 137)).normalize_eq_self]

lemma Q130_mem : Q130.map (Int.castRingHom (ZMod 137)) ∈
    RingOfIntegers.monicFactorsMod theta 137 := by
  change Q130.map (Int.castRingHom (ZMod 137)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 137)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p137]
  simp [p137Factors, Q130_map]

lemma Q23_mem : Q23.map (Int.castRingHom (ZMod 137)) ∈
    RingOfIntegers.monicFactorsMod theta 137 := by
  change Q23.map (Int.castRingHom (ZMod 137)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 137)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p137]
  simp [p137Factors, Q23_map]

lemma Q121_mem : Q121.map (Int.castRingHom (ZMod 137)) ∈
    RingOfIntegers.monicFactorsMod theta 137 := by
  change Q121.map (Int.castRingHom (ZMod 137)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 137)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p137]
  simp [p137Factors, Q121_map]

/-- Genuine prime ideals of the maximal order associated to the three roots. -/
noncomputable def prime130 : (Ideal.span {(137 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p137_dvd_exponent).symm ⟨Q130.map _, Q130_mem⟩
noncomputable def prime23 : (Ideal.span {(137 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p137_dvd_exponent).symm ⟨Q23.map _, Q23_mem⟩
noncomputable def prime121 : (Ideal.span {(137 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p137_dvd_exponent).symm ⟨Q121.map _, Q121_mem⟩

lemma prime130_eq_span : prime130.1 = Ideal.span
    {(137 : 𝓞 K28Cubic.K), aeval theta Q130} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p137_dvd_exponent Q130_mem
lemma prime23_eq_span : prime23.1 = Ideal.span
    {(137 : 𝓞 K28Cubic.K), aeval theta Q23} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p137_dvd_exponent Q23_mem
lemma prime121_eq_span : prime121.1 = Ideal.span
    {(137 : 𝓞 K28Cubic.K), aeval theta Q121} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p137_dvd_exponent Q121_mem

lemma hmap_p137_ne_zero : K28Cubic.h.map (Int.castRingHom (ZMod 137)) ≠ 0 :=
  (K28Cubic.h_monic.map _).ne_zero

lemma factors130_23_ne : (X - C (t130 : ZMod 137)) ≠ X - C (t23 : ZMod 137) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t130 : ZMod 137) = t23 := by simpa using h'
  exact (by decide : (t130 : ZMod 137) ≠ t23) he
lemma factors130_121_ne : (X - C (t130 : ZMod 137)) ≠ X - C (t121 : ZMod 137) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t130 : ZMod 137) = t121 := by simpa using h'
  exact (by decide : (t130 : ZMod 137) ≠ t121) he
lemma factors23_121_ne : (X - C (t23 : ZMod 137)) ≠ X - C (t121 : ZMod 137) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t23 : ZMod 137) = t121 := by simpa using h'
  exact (by decide : (t23 : ZMod 137) ≠ t121) he

lemma root130_ne_root23 : (t130 : ZMod 137) ≠ t23 := by decide
lemma root130_ne_root121 : (t130 : ZMod 137) ≠ t121 := by decide
lemma root23_ne_root121 : (t23 : ZMod 137) ≠ t121 := by decide

lemma prime130_ramification : prime130.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime130]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p137_dvd_exponent Q130_mem, minpoly_theta, Q130_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p137, (monic_X_sub_C (t130 : ZMod 137)).normalize_eq_self]
  simp only [p137Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne factors130_23_ne,
    Multiset.count_cons_of_ne factors130_121_ne, Multiset.count_zero]

lemma prime23_ramification : prime23.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime23]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p137_dvd_exponent Q23_mem, minpoly_theta, Q23_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p137, (monic_X_sub_C (t23 : ZMod 137)).normalize_eq_self]
  simp only [p137Factors]
  rw [Multiset.count_cons_of_ne factors130_23_ne.symm, Multiset.count_cons_self,
    Multiset.count_cons_of_ne factors23_121_ne, Multiset.count_zero]

lemma prime121_ramification : prime121.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime121]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p137_dvd_exponent Q121_mem, minpoly_theta, Q121_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p137, (monic_X_sub_C (t121 : ZMod 137)).normalize_eq_self]
  simp only [p137Factors]
  rw [Multiset.count_cons_of_ne factors130_121_ne.symm,
    Multiset.count_cons_of_ne factors23_121_ne.symm, Multiset.count_cons_self,
    Multiset.count_zero]

lemma prime130_inertia : prime130.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime130]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p137_dvd_exponent Q130_mem, Q130_map, natDegree_X_sub_C]
lemma prime23_inertia : prime23.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime23]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p137_dvd_exponent Q23_mem, Q23_map, natDegree_X_sub_C]
lemma prime121_inertia : prime121.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime121]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p137_dvd_exponent Q121_mem, Q121_map, natDegree_X_sub_C]

/-- The three displayed ideals exhaust the fibre above 137. -/
lemma primesOver_p137_eq :
    (Ideal.span {(137 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {prime130.1, prime23.1, prime121.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(137 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p137_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p137_dvd_exponent P' : (ZMod 137)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map
          (Int.castRingHom (ZMod 137)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p137] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p137_dvd_exponent P' : (ZMod 137)[X]) =
          X - C (t130 : ZMod 137) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p137_dvd_exponent P' : (ZMod 137)[X]) = X - C (t23 : ZMod 137) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p137_dvd_exponent P' : (ZMod 137)[X]) = X - C (t121 : ZMod 137) := by
      simpa [p137Factors] using hf
    rcases hf' with h17 | h19 | h21
    · have hs : P' = prime130 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p137_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime130, Q130_map] using h17
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = prime23 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p137_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime23, Q23_map] using h19
      exact Or.inr (Or.inl (congrArg Subtype.val hs))
    · have hs : P' = prime121 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p137_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime121, Q121_map] using h21
      exact Or.inr (Or.inr (congrArg Subtype.val hs))
  · intro hP
    rcases hP with rfl | hP
    · exact prime130.2
    rcases hP with rfl | hP
    · exact prime23.2
    subst P
    exact prime121.2

lemma prime130_ne_prime23 : prime130.1 ≠ prime23.1 := by
  intro h
  have hs : prime130 = prime23 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(137 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p137_dvd_exponent z : (ZMod 137)[X])) hs
  have he' : Q130.map (Int.castRingHom (ZMod 137)) = Q23.map (Int.castRingHom (ZMod 137)) := by
    simpa [prime130, prime23] using he
  rw [Q130_map, Q23_map] at he'
  exact factors130_23_ne he'
lemma prime130_ne_prime121 : prime130.1 ≠ prime121.1 := by
  intro h
  have hs : prime130 = prime121 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(137 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p137_dvd_exponent z : (ZMod 137)[X])) hs
  have he' : Q130.map (Int.castRingHom (ZMod 137)) = Q121.map (Int.castRingHom (ZMod 137)) := by
    simpa [prime130, prime121] using he
  rw [Q130_map, Q121_map] at he'
  exact factors130_121_ne he'
lemma prime23_ne_prime121 : prime23.1 ≠ prime121.1 := by
  intro h
  have hs : prime23 = prime121 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(137 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p137_dvd_exponent z : (ZMod 137)[X])) hs
  have he' : Q23.map (Int.castRingHom (ZMod 137)) = Q121.map (Int.castRingHom (ZMod 137)) := by
    simpa [prime23, prime121] using he
  rw [Q23_map, Q121_map] at he'
  exact factors23_121_ne he'

lemma absNorm_prime130 : prime130.1.absNorm = 137 := by
  letI : prime130.1.LiesOver (Ideal.span {(137 : ℤ)}) := prime130.2.2
  have h := Ideal.pow_inertiaDeg (137 : ℕ) prime130.1
  rw [prime130_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime23 : prime23.1.absNorm = 137 := by
  letI : prime23.1.LiesOver (Ideal.span {(137 : ℤ)}) := prime23.2.2
  have h := Ideal.pow_inertiaDeg (137 : ℕ) prime23.1
  rw [prime23_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime121 : prime121.1.absNorm = 137 := by
  letI : prime121.1.LiesOver (Ideal.span {(137 : ℤ)}) := prime121.2.2
  have h := Ideal.pow_inertiaDeg (137 : ℕ) prime121.1
  rw [prime121_inertia, pow_one] at h
  exact h.symm

local instance span_p137_isMaximal : (Ideal.span {(137 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (137 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (137 : ℤ))).isMaximal (by simp)

/-- The literal ideal identity behind raw relation row 133649. -/
theorem scalar_p137_factorization :
    Ideal.span {(137 : 𝓞 K28Cubic.K)} = prime130.1 * prime23.1 * prime121.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(137 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p137_eq, Set.toFinset_insert,
    Set.toFinset_singleton] at hmap
  simpa [prime130_ramification, prime23_ramification, prime121_ramification,
    prime130_ne_prime23, prime130_ne_prime121, prime23_ne_prime121, mul_assoc] using hmap

/-- The same three primes as height-one spectrum points. -/
noncomputable def v130 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime130.1
  isPrime := prime130.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime130.2
noncomputable def v23 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime23.1
  isPrime := prime23.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime23.2
noncomputable def v121 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime121.1
  isPrime := prime121.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime121.2

/-- The induced relation in the genuine ordinary ideal class group, using
Mathlib's ideal-class map directly. -/
theorem mk0_prime130_mul_prime23_mul_prime121 :
    ClassGroup.mk0 ⟨prime130.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime130.2)⟩ *
    ClassGroup.mk0 ⟨prime23.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime23.2)⟩ *
    ClassGroup.mk0 ⟨prime121.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime121.2)⟩ = 1 := by
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime130.1 * prime23.1 * prime121.1).IsPrincipal
  rw [← scalar_p137_factorization]
  exact ⟨137, rfl⟩

/-- Additive `hA` shape for the scalar raw row: all three retained
coordinates have coefficient one and their sum vanishes. -/
theorem raw_row_133649_additive :
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime130.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime130.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime23.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime23.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime121.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime121.2)⟩) = 0 := by
  simp only [one_zsmul]
  change Additive.ofMul (ClassGroup.mk0 ⟨prime130.1, _⟩ *
    ClassGroup.mk0 ⟨prime23.1, _⟩ * ClassGroup.mk0 ⟨prime121.1, _⟩) = Additive.ofMul 1
  rw [mk0_prime130_mul_prime23_mul_prime121]

/-- The three raw columns in their literal raw-file order. -/
noncomputable def rawFibre137 : Fin 3 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![v130, v23, v121]

/-- Their zero-based positions and `r`-labels in `Columns.txt`. -/
def rawOriginalColumn137 : Fin 3 → Nat := ![38, 39, 40]
def rawTag137 : Fin 3 → Nat := ![49, 102, 129]

@[simp] lemma rawOriginalColumn137_apply : rawOriginalColumn137 = ![38, 39, 40] := rfl
@[simp] lemma rawTag137_apply : rawTag137 = ![49, 102, 129] := rfl

/-- The scalar row transported with both its finite index family and its raw
ordering retained; no unordered fibre permutation is hidden. -/
theorem raw_row_133649_family :
    (1 : ℤ) • Additive.ofMul (rawFibre137 0).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre137 1).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre137 2).classGroupMk = 0 := by
  simpa [rawFibre137, HeightOneSpectrum.classGroupMk, v130, v23, v121] using raw_row_133649_additive

#print axioms Elkies28.K28RawSegment137.rawEval_model_change
#print axioms Elkies28.K28RawSegment137.rawRoot49_is_root
#print axioms Elkies28.K28RawSegment137.rawRoot102_is_root
#print axioms Elkies28.K28RawSegment137.rawRoot129_is_root
#print axioms Elkies28.K28RawSegment137.not_p137_dvd_exponent
#print axioms Elkies28.K28RawSegment137.h_map_p137
#print axioms Elkies28.K28RawSegment137.primesOver_p137_eq
#print axioms Elkies28.K28RawSegment137.scalar_p137_factorization
#print axioms Elkies28.K28RawSegment137.mk0_prime130_mul_prime23_mul_prime121
#print axioms Elkies28.K28RawSegment137.raw_row_133649_additive
#print axioms Elkies28.K28RawSegment137.raw_row_133649_family

#print axioms Elkies28.K28RawSegment137.absNorm_prime130
#print axioms Elkies28.K28RawSegment137.absNorm_prime23
#print axioms Elkies28.K28RawSegment137.absNorm_prime121

end
end Elkies28.K28RawSegment137
