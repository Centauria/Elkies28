/-
Actual retained factor-base columns 269--61, in literal raw-file order:
`269 r2`, `269 r115`, `269 r141`.  Their translated roots are
respectively 141, 57, 71.  All ideals belong to the genuine maximal
order `𝓞 K28Cubic.K`; the complete split fibre, e=f=1, absolute norms and
the scalar ordinary-class relation at zero-based row 133652 are proved.
No class-group generation or relation-rank assumption is used.
-/
import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawSegment269

noncomputable section

open Elkies28.K28PrimeThree

local instance : Fact (Nat.Prime 269) := ⟨by norm_num⟩

/-- The conductor exponent is coprime to 269, certified by the derivative norm. -/
theorem not_p269_dvd_exponent : ¬ 269 ∣ RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at h'

/-- Actual roots of the translated K28 cubic modulo 269. -/
def t141 : ℤ := 141
def t57 : ℤ := 57
def t71 : ℤ := 71

/-- The literal raw labels `r2`, `r115`, `r141` as residues modulo 269. -/
def rawRoot2 : ZMod 269 := 2
def rawRoot115 : ZMod 269 := 115
def rawRoot141 : ZMod 269 := 141

/-- Evaluation of the translated monic model modulo 269. -/
def hEval (t : ZMod 269) : ZMod 269 :=
  t ^ 3 + (K28Cubic.cubA : ZMod 269) * t + (K28Cubic.cubC : ZMod 269)

/-- Evaluation of the original, nonmonic raw model modulo 269. -/
def rawEval (r : ZMod 269) : ZMod 269 :=
  (K28Cubic.c1 : ZMod 269) * r ^ 3 + (K28Cubic.c2 : ZMod 269) * r ^ 2 +
    (K28Cubic.c3 : ZMod 269) * r + (K28Cubic.c4 : ZMod 269)

/-- The raw/translated model-change identity, valid directly modulo 269.
This is the finite-field version used by the root-labelled factor base. -/
lemma rawEval_model_change (r t : ZMod 269)
    (hrt : -((K28Cubic.c1 : ZMod 269) * r + (K28Cubic.k : ZMod 269)) = t) :
    (K28Cubic.c1 : ZMod 269) ^ 3 * rawEval r = -(K28Cubic.c1 : ZMod 269) * hEval t := by
  rw [← hrt]
  norm_num [rawEval, hEval, K28Cubic.c1, K28Cubic.c2, K28Cubic.c3, K28Cubic.c4,
    K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]
  ring

lemma rawRoot2_model_change :
    -((K28Cubic.c1 : ZMod 269) * rawRoot2 + (K28Cubic.k : ZMod 269)) = t141 := by
  decide
lemma rawRoot115_model_change :
    -((K28Cubic.c1 : ZMod 269) * rawRoot115 + (K28Cubic.k : ZMod 269)) = t57 := by
  decide
lemma rawRoot141_model_change :
    -((K28Cubic.c1 : ZMod 269) * rawRoot141 + (K28Cubic.k : ZMod 269)) = t71 := by
  decide

lemma hEval_t141 : hEval t141 = 0 := by
  decide
lemma hEval_t57 : hEval t57 = 0 := by
  decide
lemma hEval_t71 : hEval t71 = 0 := by
  decide

lemma c1_p269_ne_zero : (K28Cubic.c1 : ZMod 269) ≠ 0 := by
  decide

/-- The raw labels are actual roots of the original raw polynomial modulo 269. -/
theorem rawRoot2_is_root : rawEval rawRoot2 = 0 := by
  have h := rawEval_model_change rawRoot2 t141 rawRoot2_model_change
  rw [hEval_t141, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p269_ne_zero)
theorem rawRoot115_is_root : rawEval rawRoot115 = 0 := by
  have h := rawEval_model_change rawRoot115 t57 rawRoot115_model_change
  rw [hEval_t57, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p269_ne_zero)
theorem rawRoot141_is_root : rawEval rawRoot141 = 0 := by
  have h := rawEval_model_change rawRoot141 t71 rawRoot141_model_change
  rw [hEval_t71, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_p269_ne_zero)

/-- Integral lifts of the three linear factors modulo 269. -/
def Q141 : ℤ[X] := X - C t141
def Q57 : ℤ[X] := X - C t57
def Q71 : ℤ[X] := X - C t71

lemma Q141_map : Q141.map (Int.castRingHom (ZMod 269)) = X - C (t141 : ZMod 269) := by
  simp [Q141]
lemma Q57_map : Q57.map (Int.castRingHom (ZMod 269)) = X - C (t57 : ZMod 269) := by
  simp [Q57]
lemma Q71_map : Q71.map (Int.castRingHom (ZMod 269)) = X - C (t71 : ZMod 269) := by
  simp [Q71]

/-- The full three-factor decomposition; its primes are the three retained
primes above 269 in the scalar raw row, in the literal raw-root order. -/
def p269Factors : Multiset ((ZMod 269)[X]) :=
  (X - C (t141 : ZMod 269)) ::ₘ (X - C (t57 : ZMod 269)) ::ₘ
    (X - C (t71 : ZMod 269)) ::ₘ 0

lemma h_map_p269 :
    K28Cubic.h.map (Int.castRingHom (ZMod 269)) = p269Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 269)) =
    (X - C (t141 : ZMod 269)) * ((X - C (t57 : ZMod 269)) *
      ((X - C (t71 : ZMod 269)) * 1))
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 269) K28Cubic.cubA = 37 by decide,
    show Int.castRingHom (ZMod 269) K28Cubic.cubC = 191 by decide]
  norm_num [t141, t57, t71]
  have hsum : (141 : ZMod 269) + 57 + 71 = 0 := by decide
  have hsumC : (C (141 : ZMod 269) : (ZMod 269)[X]) + C 57 + C 71 = 0 := by
    simpa only [C_add, C_0] using congrArg (C : ZMod 269 → (ZMod 269)[X]) hsum
  have hpair : (141 : ZMod 269) * 57 + 141 * 71 + 57 * 71 = 37 := by decide
  have hpairC : (C (141 : ZMod 269) : (ZMod 269)[X]) * C 57 + C 141 * C 71 +
      C 57 * C 71 = C 37 := by
    simpa only [C_add, C_mul] using congrArg (C : ZMod 269 → (ZMod 269)[X]) hpair
  have hprod : (141 : ZMod 269) * 57 * 71 = -191 := by decide
  have hprodC : (C (141 : ZMod 269) : (ZMod 269)[X]) * C 57 * C 71 = -C 191 := by
    simpa only [C_mul, C_neg] using congrArg (C : ZMod 269 → (ZMod 269)[X]) hprod
  linear_combination X ^ 2 * hsumC - X * hpairC + hprodC

lemma normalizedFactors_h_map_p269 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 269))) = p269Factors := by
  have hi : ∀ q ∈ p269Factors, Irreducible q := by
    intro q hq
    simp only [p269Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
  rw [h_map_p269, normalizedFactors_prod_eq p269Factors hi]
  simp only [p269Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t141 : ZMod 269)).normalize_eq_self,
    (monic_X_sub_C (t57 : ZMod 269)).normalize_eq_self,
    (monic_X_sub_C (t71 : ZMod 269)).normalize_eq_self]

lemma Q141_mem : Q141.map (Int.castRingHom (ZMod 269)) ∈
    RingOfIntegers.monicFactorsMod theta 269 := by
  change Q141.map (Int.castRingHom (ZMod 269)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 269)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p269]
  simp [p269Factors, Q141_map]

lemma Q57_mem : Q57.map (Int.castRingHom (ZMod 269)) ∈
    RingOfIntegers.monicFactorsMod theta 269 := by
  change Q57.map (Int.castRingHom (ZMod 269)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 269)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p269]
  simp [p269Factors, Q57_map]

lemma Q71_mem : Q71.map (Int.castRingHom (ZMod 269)) ∈
    RingOfIntegers.monicFactorsMod theta 269 := by
  change Q71.map (Int.castRingHom (ZMod 269)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 269)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p269]
  simp [p269Factors, Q71_map]

/-- Genuine prime ideals of the maximal order associated to the three roots. -/
noncomputable def prime141 : (Ideal.span {(269 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p269_dvd_exponent).symm ⟨Q141.map _, Q141_mem⟩
noncomputable def prime57 : (Ideal.span {(269 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p269_dvd_exponent).symm ⟨Q57.map _, Q57_mem⟩
noncomputable def prime71 : (Ideal.span {(269 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p269_dvd_exponent).symm ⟨Q71.map _, Q71_mem⟩

lemma prime141_eq_span : prime141.1 = Ideal.span
    {(269 : 𝓞 K28Cubic.K), aeval theta Q141} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p269_dvd_exponent Q141_mem
lemma prime57_eq_span : prime57.1 = Ideal.span
    {(269 : 𝓞 K28Cubic.K), aeval theta Q57} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p269_dvd_exponent Q57_mem
lemma prime71_eq_span : prime71.1 = Ideal.span
    {(269 : 𝓞 K28Cubic.K), aeval theta Q71} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p269_dvd_exponent Q71_mem

lemma hmap_p269_ne_zero : K28Cubic.h.map (Int.castRingHom (ZMod 269)) ≠ 0 :=
  (K28Cubic.h_monic.map _).ne_zero

lemma factors141_57_ne : (X - C (t141 : ZMod 269)) ≠ X - C (t57 : ZMod 269) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t141 : ZMod 269) = t57 := by simpa using h'
  exact (by decide : (t141 : ZMod 269) ≠ t57) he
lemma factors141_71_ne : (X - C (t141 : ZMod 269)) ≠ X - C (t71 : ZMod 269) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t141 : ZMod 269) = t71 := by simpa using h'
  exact (by decide : (t141 : ZMod 269) ≠ t71) he
lemma factors57_71_ne : (X - C (t57 : ZMod 269)) ≠ X - C (t71 : ZMod 269) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t57 : ZMod 269) = t71 := by simpa using h'
  exact (by decide : (t57 : ZMod 269) ≠ t71) he

lemma root141_ne_root57 : (t141 : ZMod 269) ≠ t57 := by decide
lemma root141_ne_root71 : (t141 : ZMod 269) ≠ t71 := by decide
lemma root57_ne_root71 : (t57 : ZMod 269) ≠ t71 := by decide

lemma prime141_ramification : prime141.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime141]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p269_dvd_exponent Q141_mem, minpoly_theta, Q141_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p269, (monic_X_sub_C (t141 : ZMod 269)).normalize_eq_self]
  simp only [p269Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne factors141_57_ne,
    Multiset.count_cons_of_ne factors141_71_ne, Multiset.count_zero]

lemma prime57_ramification : prime57.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime57]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p269_dvd_exponent Q57_mem, minpoly_theta, Q57_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p269, (monic_X_sub_C (t57 : ZMod 269)).normalize_eq_self]
  simp only [p269Factors]
  rw [Multiset.count_cons_of_ne factors141_57_ne.symm, Multiset.count_cons_self,
    Multiset.count_cons_of_ne factors57_71_ne, Multiset.count_zero]

lemma prime71_ramification : prime71.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime71]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p269_dvd_exponent Q71_mem, minpoly_theta, Q71_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p269, (monic_X_sub_C (t71 : ZMod 269)).normalize_eq_self]
  simp only [p269Factors]
  rw [Multiset.count_cons_of_ne factors141_71_ne.symm,
    Multiset.count_cons_of_ne factors57_71_ne.symm, Multiset.count_cons_self,
    Multiset.count_zero]

lemma prime141_inertia : prime141.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime141]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p269_dvd_exponent Q141_mem, Q141_map, natDegree_X_sub_C]
lemma prime57_inertia : prime57.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime57]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p269_dvd_exponent Q57_mem, Q57_map, natDegree_X_sub_C]
lemma prime71_inertia : prime71.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime71]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p269_dvd_exponent Q71_mem, Q71_map, natDegree_X_sub_C]

/-- The three displayed ideals exhaust the fibre above 269. -/
lemma primesOver_p269_eq :
    (Ideal.span {(269 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {prime141.1, prime57.1, prime71.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(269 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p269_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p269_dvd_exponent P' : (ZMod 269)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map
          (Int.castRingHom (ZMod 269)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p269] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p269_dvd_exponent P' : (ZMod 269)[X]) =
          X - C (t141 : ZMod 269) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p269_dvd_exponent P' : (ZMod 269)[X]) = X - C (t57 : ZMod 269) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p269_dvd_exponent P' : (ZMod 269)[X]) = X - C (t71 : ZMod 269) := by
      simpa [p269Factors] using hf
    rcases hf' with h17 | h19 | h21
    · have hs : P' = prime141 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p269_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime141, Q141_map] using h17
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = prime57 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p269_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime57, Q57_map] using h19
      exact Or.inr (Or.inl (congrArg Subtype.val hs))
    · have hs : P' = prime71 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p269_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime71, Q71_map] using h21
      exact Or.inr (Or.inr (congrArg Subtype.val hs))
  · intro hP
    rcases hP with rfl | hP
    · exact prime141.2
    rcases hP with rfl | hP
    · exact prime57.2
    subst P
    exact prime71.2

lemma prime141_ne_prime57 : prime141.1 ≠ prime57.1 := by
  intro h
  have hs : prime141 = prime57 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(269 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p269_dvd_exponent z : (ZMod 269)[X])) hs
  have he' : Q141.map (Int.castRingHom (ZMod 269)) = Q57.map (Int.castRingHom (ZMod 269)) := by
    simpa [prime141, prime57] using he
  rw [Q141_map, Q57_map] at he'
  exact factors141_57_ne he'
lemma prime141_ne_prime71 : prime141.1 ≠ prime71.1 := by
  intro h
  have hs : prime141 = prime71 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(269 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p269_dvd_exponent z : (ZMod 269)[X])) hs
  have he' : Q141.map (Int.castRingHom (ZMod 269)) = Q71.map (Int.castRingHom (ZMod 269)) := by
    simpa [prime141, prime71] using he
  rw [Q141_map, Q71_map] at he'
  exact factors141_71_ne he'
lemma prime57_ne_prime71 : prime57.1 ≠ prime71.1 := by
  intro h
  have hs : prime57 = prime71 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(269 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p269_dvd_exponent z : (ZMod 269)[X])) hs
  have he' : Q57.map (Int.castRingHom (ZMod 269)) = Q71.map (Int.castRingHom (ZMod 269)) := by
    simpa [prime57, prime71] using he
  rw [Q57_map, Q71_map] at he'
  exact factors57_71_ne he'

lemma absNorm_prime141 : prime141.1.absNorm = 269 := by
  letI : prime141.1.LiesOver (Ideal.span {(269 : ℤ)}) := prime141.2.2
  have h := Ideal.pow_inertiaDeg (269 : ℕ) prime141.1
  rw [prime141_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime57 : prime57.1.absNorm = 269 := by
  letI : prime57.1.LiesOver (Ideal.span {(269 : ℤ)}) := prime57.2.2
  have h := Ideal.pow_inertiaDeg (269 : ℕ) prime57.1
  rw [prime57_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime71 : prime71.1.absNorm = 269 := by
  letI : prime71.1.LiesOver (Ideal.span {(269 : ℤ)}) := prime71.2.2
  have h := Ideal.pow_inertiaDeg (269 : ℕ) prime71.1
  rw [prime71_inertia, pow_one] at h
  exact h.symm

local instance span_p269_isMaximal : (Ideal.span {(269 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (269 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (269 : ℤ))).isMaximal (by simp)

/-- The literal ideal identity behind raw relation row 133652. -/
theorem scalar_p269_factorization :
    Ideal.span {(269 : 𝓞 K28Cubic.K)} = prime141.1 * prime57.1 * prime71.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(269 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p269_eq, Set.toFinset_insert,
    Set.toFinset_singleton] at hmap
  simpa [prime141_ramification, prime57_ramification, prime71_ramification,
    prime141_ne_prime57, prime141_ne_prime71, prime57_ne_prime71, mul_assoc] using hmap

/-- The same three primes as height-one spectrum points. -/
noncomputable def v141 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime141.1
  isPrime := prime141.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime141.2
noncomputable def v57 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime57.1
  isPrime := prime57.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime57.2
noncomputable def v71 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime71.1
  isPrime := prime71.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime71.2

/-- The induced relation in the genuine ordinary ideal class group, using
Mathlib's ideal-class map directly. -/
theorem mk0_prime141_mul_prime57_mul_prime71 :
    ClassGroup.mk0 ⟨prime141.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime141.2)⟩ *
    ClassGroup.mk0 ⟨prime57.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime57.2)⟩ *
    ClassGroup.mk0 ⟨prime71.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime71.2)⟩ = 1 := by
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime141.1 * prime57.1 * prime71.1).IsPrincipal
  rw [← scalar_p269_factorization]
  exact ⟨269, rfl⟩

/-- Additive `hA` shape for the scalar raw row: all three retained
coordinates have coefficient one and their sum vanishes. -/
theorem raw_row_133652_additive :
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime141.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime141.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime57.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime57.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime71.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime71.2)⟩) = 0 := by
  simp only [one_zsmul]
  change Additive.ofMul (ClassGroup.mk0 ⟨prime141.1, _⟩ *
    ClassGroup.mk0 ⟨prime57.1, _⟩ * ClassGroup.mk0 ⟨prime71.1, _⟩) = Additive.ofMul 1
  rw [mk0_prime141_mul_prime57_mul_prime71]

/-- The three raw columns in their literal raw-file order. -/
noncomputable def rawFibre269 : Fin 3 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![v141, v57, v71]

/-- Their zero-based positions and `r`-labels in `Columns.txt`. -/
def rawOriginalColumn269 : Fin 3 → Nat := ![59, 60, 61]
def rawTag269 : Fin 3 → Nat := ![2, 115, 141]

@[simp] lemma rawOriginalColumn269_apply : rawOriginalColumn269 = ![59, 60, 61] := rfl
@[simp] lemma rawTag269_apply : rawTag269 = ![2, 115, 141] := rfl

/-- The scalar row transported with both its finite index family and its raw
ordering retained; no unordered fibre permutation is hidden. -/
theorem raw_row_133652_family :
    (1 : ℤ) • Additive.ofMul (rawFibre269 0).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre269 1).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre269 2).classGroupMk = 0 := by
  simpa [rawFibre269, HeightOneSpectrum.classGroupMk, v141, v57, v71] using raw_row_133652_additive

#print axioms Elkies28.K28RawSegment269.rawEval_model_change
#print axioms Elkies28.K28RawSegment269.rawRoot2_is_root
#print axioms Elkies28.K28RawSegment269.rawRoot115_is_root
#print axioms Elkies28.K28RawSegment269.rawRoot141_is_root
#print axioms Elkies28.K28RawSegment269.not_p269_dvd_exponent
#print axioms Elkies28.K28RawSegment269.h_map_p269
#print axioms Elkies28.K28RawSegment269.primesOver_p269_eq
#print axioms Elkies28.K28RawSegment269.scalar_p269_factorization
#print axioms Elkies28.K28RawSegment269.mk0_prime141_mul_prime57_mul_prime71
#print axioms Elkies28.K28RawSegment269.raw_row_133652_additive
#print axioms Elkies28.K28RawSegment269.raw_row_133652_family

#print axioms Elkies28.K28RawSegment269.absNorm_prime141
#print axioms Elkies28.K28RawSegment269.absNorm_prime57
#print axioms Elkies28.K28RawSegment269.absNorm_prime71

end
end Elkies28.K28RawSegment269
