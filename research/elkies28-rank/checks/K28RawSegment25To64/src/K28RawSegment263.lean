import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment263

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 263) := ⟨by norm_num⟩

/-- Raw zero-based column 58 is `263 r23`; its translated root is 37. -/
def rawRoot23 : ZMod 263 := 23
def t37 : ℤ := 37

lemma rawRoot23_model_change :
    -((K28Cubic.c1 : ZMod 263) * rawRoot23 + (K28Cubic.k : ZMod 263)) = t37 := by decide
lemma hEval_t37 : hEval 263 t37 = 0 := by decide
lemma c1_p263_ne_zero : (K28Cubic.c1 : ZMod 263) ≠ 0 := by decide

theorem rawRoot23_is_root : rawEval 263 rawRoot23 = 0 :=
  rawRoot_is_root 263 rawRoot23 t37 rawRoot23_model_change hEval_t37 c1_p263_ne_zero

theorem not_p263_dvd_exponent : ¬ 263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q37 : ℤ[X] := X - C t37
def Qquad : ℤ[X] := X ^ 2 + C t37 * X + C 247

lemma Q37_map : Q37.map (Int.castRingHom (ZMod 263)) = X - C (t37 : ZMod 263) := by simp [Q37]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 263)) =
    X ^ 2 + C (t37 : ZMod 263) * X + C 247 := by simp [Qquad, C_ofNat]

def p263Factors : Multiset ((ZMod 263)[X]) :=
  (X - C (t37 : ZMod 263)) ::ₘ (X ^ 2 + C (t37 : ZMod 263) * X + C 247) ::ₘ 0

lemma h_map_p263 :
    K28Cubic.h.map (Int.castRingHom (ZMod 263)) = p263Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 263)) =
    (X - C (t37 : ZMod 263)) * ((X ^ 2 + C (t37 : ZMod 263) * X + C 247) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 263) K28Cubic.cubA = 193 by decide,
    show Int.castRingHom (ZMod 263) K28Cubic.cubC = 66 by decide]
  have hlin : (247 : ZMod 263) - 37 ^ 2 = 193 := by decide
  have hconst : -(37 : ZMod 263) * 247 = 66 := by decide
  have hlinC : (C (247 : ZMod 263) : (ZMod 263)[X]) - C (37 : ZMod 263) ^ 2 = C 193 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 263 → (ZMod 263)[X]) hlin
  have hconstC : -(C (37 : ZMod 263) : (ZMod 263)[X]) * C 247 = C 66 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 263 → (ZMod 263)[X]) hconst
  norm_num [t37]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t37 : ZMod 263) * X + C 247).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t37 : ZMod 263) * X + C 247).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 263,
    ¬ (X ^ 2 + C (t37 : ZMod 263) * X + C 247).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t37 : ZMod 263) * X + C 247) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p263 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 263))) = p263Factors := by
  have hi : ∀ q ∈ p263Factors, Irreducible q := by
    intro q hq
    simp only [p263Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p263, normalizedFactors_prod_eq p263Factors hi]
  simp only [p263Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t37 : ZMod 263)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q37_mem : Q37.map (Int.castRingHom (ZMod 263)) ∈
    RingOfIntegers.monicFactorsMod theta 263 := by
  change Q37.map (Int.castRingHom (ZMod 263)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 263)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p263]
  simp [p263Factors, Q37_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 263)) ∈
    RingOfIntegers.monicFactorsMod theta 263 := by
  change Qquad.map (Int.castRingHom (ZMod 263)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 263)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p263]
  simp [p263Factors, Qquad_map]

noncomputable def prime37 : (Ideal.span {(263 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p263_dvd_exponent).symm ⟨Q37.map _, Q37_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(263 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p263_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime37_eq_span : prime37.1 = Ideal.span {(263 : 𝓞 K28Cubic.K), aeval theta Q37} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p263_dvd_exponent Q37_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(263 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p263_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t37 : ZMod 263)) ≠
    (X ^ 2 + C (t37 : ZMod 263) * X + C 247) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t37 : ZMod 263) : (ZMod 263)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime37_ramification : prime37.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime37]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p263_dvd_exponent Q37_mem, minpoly_theta, Q37_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p263, (monic_X_sub_C (t37 : ZMod 263)).normalize_eq_self]
  simp only [p263Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p263_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p263, quadratic_monic.normalize_eq_self]
  simp only [p263Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime37_inertia : prime37.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime37]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p263_dvd_exponent Q37_mem, Q37_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p263_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p263_eq :
    (Ideal.span {(263 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime37.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(263 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p263_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p263_dvd_exponent P' : (ZMod 263)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 263)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p263] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p263_dvd_exponent P' : (ZMod 263)[X]) = X - C (t37 : ZMod 263) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p263_dvd_exponent P' : (ZMod 263)[X]) =
            X ^ 2 + C (t37 : ZMod 263) * X + C 247 := by
      simpa [p263Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime37 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p263_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime37, Q37_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p263_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime37.2
    · exact primeQuadratic.2

lemma prime37_ne_primeQuadratic : prime37.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime37 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(263 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p263_dvd_exponent z : (ZMod 263)[X])) hs
  have he' : Q37.map (Int.castRingHom (ZMod 263)) = Qquad.map (Int.castRingHom (ZMod 263)) := by
    simpa [prime37, primeQuadratic] using he
  rw [Q37_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime37 : prime37.1.absNorm = 263 := by
  letI : prime37.1.LiesOver (Ideal.span {(263 : ℤ)}) := prime37.2.2
  have h := Ideal.pow_inertiaDeg (263 : ℕ) prime37.1
  rw [prime37_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 263 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(263 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (263 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p263_isMaximal : (Ideal.span {(263 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (263 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (263 : ℤ))).isMaximal (by simp)

theorem scalar_p263_factorization :
    Ideal.span {(263 : 𝓞 K28Cubic.K)} = prime37.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(263 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p263_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime37_ramification, primeQuadratic_ramification, prime37_ne_primeQuadratic] using hmap

noncomputable def v37 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime37.1
  isPrime := prime37.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime37.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre263 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v37]
def rawOriginalColumn263 : Fin 1 → Nat := ![58]
def rawTag263 : Fin 1 → Nat := ![23]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p263_class_relation :
    v37.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime37.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime37.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p263_factorization]
  exact ⟨263, rfl⟩

#print axioms Elkies28.K28RawSegment263.rawRoot23_is_root
#print axioms Elkies28.K28RawSegment263.primesOver_p263_eq
#print axioms Elkies28.K28RawSegment263.absNorm_prime37
#print axioms Elkies28.K28RawSegment263.scalar_p263_factorization
#print axioms Elkies28.K28RawSegment263.scalar_p263_class_relation

end
end Elkies28.K28RawSegment263
