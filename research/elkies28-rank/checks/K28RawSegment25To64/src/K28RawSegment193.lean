import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment193

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 193) := ⟨by norm_num⟩

/-- Raw zero-based column 46 is `193 r105`; its translated root is 102. -/
def rawRoot105 : ZMod 193 := 105
def t102 : ℤ := 102

lemma rawRoot105_model_change :
    -((K28Cubic.c1 : ZMod 193) * rawRoot105 + (K28Cubic.k : ZMod 193)) = t102 := by decide
lemma hEval_t102 : hEval 193 t102 = 0 := by decide
lemma c1_p193_ne_zero : (K28Cubic.c1 : ZMod 193) ≠ 0 := by decide

theorem rawRoot105_is_root : rawEval 193 rawRoot105 = 0 :=
  rawRoot_is_root 193 rawRoot105 t102 rawRoot105_model_change hEval_t102 c1_p193_ne_zero

theorem not_p193_dvd_exponent : ¬ 193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q102 : ℤ[X] := X - C t102
def Qquad : ℤ[X] := X ^ 2 + C t102 * X + C 40

lemma Q102_map : Q102.map (Int.castRingHom (ZMod 193)) = X - C (t102 : ZMod 193) := by simp [Q102]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 193)) =
    X ^ 2 + C (t102 : ZMod 193) * X + C 40 := by simp [Qquad, C_ofNat]

def p193Factors : Multiset ((ZMod 193)[X]) :=
  (X - C (t102 : ZMod 193)) ::ₘ (X ^ 2 + C (t102 : ZMod 193) * X + C 40) ::ₘ 0

lemma h_map_p193 :
    K28Cubic.h.map (Int.castRingHom (ZMod 193)) = p193Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 193)) =
    (X - C (t102 : ZMod 193)) * ((X ^ 2 + C (t102 : ZMod 193) * X + C 40) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 193) K28Cubic.cubA = 58 by decide,
    show Int.castRingHom (ZMod 193) K28Cubic.cubC = 166 by decide]
  have hlin : (40 : ZMod 193) - 102 ^ 2 = 58 := by decide
  have hconst : -(102 : ZMod 193) * 40 = 166 := by decide
  have hlinC : (C (40 : ZMod 193) : (ZMod 193)[X]) - C (102 : ZMod 193) ^ 2 = C 58 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 193 → (ZMod 193)[X]) hlin
  have hconstC : -(C (102 : ZMod 193) : (ZMod 193)[X]) * C 40 = C 166 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 193 → (ZMod 193)[X]) hconst
  norm_num [t102]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t102 : ZMod 193) * X + C 40).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t102 : ZMod 193) * X + C 40).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 193,
    ¬ (X ^ 2 + C (t102 : ZMod 193) * X + C 40).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t102 : ZMod 193) * X + C 40) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p193 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 193))) = p193Factors := by
  have hi : ∀ q ∈ p193Factors, Irreducible q := by
    intro q hq
    simp only [p193Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p193, normalizedFactors_prod_eq p193Factors hi]
  simp only [p193Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t102 : ZMod 193)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q102_mem : Q102.map (Int.castRingHom (ZMod 193)) ∈
    RingOfIntegers.monicFactorsMod theta 193 := by
  change Q102.map (Int.castRingHom (ZMod 193)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 193)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p193]
  simp [p193Factors, Q102_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 193)) ∈
    RingOfIntegers.monicFactorsMod theta 193 := by
  change Qquad.map (Int.castRingHom (ZMod 193)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 193)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p193]
  simp [p193Factors, Qquad_map]

noncomputable def prime102 : (Ideal.span {(193 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p193_dvd_exponent).symm ⟨Q102.map _, Q102_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(193 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p193_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime102_eq_span : prime102.1 = Ideal.span {(193 : 𝓞 K28Cubic.K), aeval theta Q102} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p193_dvd_exponent Q102_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(193 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p193_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t102 : ZMod 193)) ≠
    (X ^ 2 + C (t102 : ZMod 193) * X + C 40) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t102 : ZMod 193) : (ZMod 193)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime102_ramification : prime102.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime102]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p193_dvd_exponent Q102_mem, minpoly_theta, Q102_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p193, (monic_X_sub_C (t102 : ZMod 193)).normalize_eq_self]
  simp only [p193Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p193_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p193, quadratic_monic.normalize_eq_self]
  simp only [p193Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime102_inertia : prime102.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime102]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p193_dvd_exponent Q102_mem, Q102_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p193_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p193_eq :
    (Ideal.span {(193 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime102.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(193 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p193_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p193_dvd_exponent P' : (ZMod 193)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 193)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p193] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p193_dvd_exponent P' : (ZMod 193)[X]) = X - C (t102 : ZMod 193) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p193_dvd_exponent P' : (ZMod 193)[X]) =
            X ^ 2 + C (t102 : ZMod 193) * X + C 40 := by
      simpa [p193Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime102 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p193_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime102, Q102_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p193_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime102.2
    · exact primeQuadratic.2

lemma prime102_ne_primeQuadratic : prime102.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime102 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(193 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p193_dvd_exponent z : (ZMod 193)[X])) hs
  have he' : Q102.map (Int.castRingHom (ZMod 193)) = Qquad.map (Int.castRingHom (ZMod 193)) := by
    simpa [prime102, primeQuadratic] using he
  rw [Q102_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime102 : prime102.1.absNorm = 193 := by
  letI : prime102.1.LiesOver (Ideal.span {(193 : ℤ)}) := prime102.2.2
  have h := Ideal.pow_inertiaDeg (193 : ℕ) prime102.1
  rw [prime102_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 193 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(193 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (193 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p193_isMaximal : (Ideal.span {(193 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (193 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (193 : ℤ))).isMaximal (by simp)

theorem scalar_p193_factorization :
    Ideal.span {(193 : 𝓞 K28Cubic.K)} = prime102.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(193 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p193_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime102_ramification, primeQuadratic_ramification, prime102_ne_primeQuadratic] using hmap

noncomputable def v102 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime102.1
  isPrime := prime102.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime102.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre193 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v102]
def rawOriginalColumn193 : Fin 1 → Nat := ![46]
def rawTag193 : Fin 1 → Nat := ![105]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p193_class_relation :
    v102.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime102.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime102.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p193_factorization]
  exact ⟨193, rfl⟩

#print axioms Elkies28.K28RawSegment193.rawRoot105_is_root
#print axioms Elkies28.K28RawSegment193.primesOver_p193_eq
#print axioms Elkies28.K28RawSegment193.absNorm_prime102
#print axioms Elkies28.K28RawSegment193.scalar_p193_factorization
#print axioms Elkies28.K28RawSegment193.scalar_p193_class_relation

end
end Elkies28.K28RawSegment193
