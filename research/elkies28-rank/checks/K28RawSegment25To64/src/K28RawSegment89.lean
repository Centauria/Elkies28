import K28RawSegmentCommon

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment89

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 89) := ⟨by norm_num⟩

/-- Raw zero-based column 28 is `89 r3`; its translated root is 29. -/
def rawRoot3 : ZMod 89 := 3
def t29 : ℤ := 29

lemma rawRoot3_model_change :
    -((K28Cubic.c1 : ZMod 89) * rawRoot3 + (K28Cubic.k : ZMod 89)) = t29 := by decide
lemma hEval_t29 : hEval 89 t29 = 0 := by decide
lemma c1_eightyNine_ne_zero : (K28Cubic.c1 : ZMod 89) ≠ 0 := by decide

theorem rawRoot3_is_root : rawEval 89 rawRoot3 = 0 :=
  rawRoot_is_root 89 rawRoot3 t29 rawRoot3_model_change hEval_t29 c1_eightyNine_ne_zero

theorem not_eightyNine_dvd_exponent : ¬ 89 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 89 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q29 : ℤ[X] := X - C t29
def Qquad : ℤ[X] := X ^ 2 + C t29 * X + C 47

lemma Q29_map : Q29.map (Int.castRingHom (ZMod 89)) = X - C (t29 : ZMod 89) := by simp [Q29]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 89)) =
    X ^ 2 + C (t29 : ZMod 89) * X + C 47 := by simp [Qquad, C_ofNat]

def eightyNineFactors : Multiset ((ZMod 89)[X]) :=
  (X - C (t29 : ZMod 89)) ::ₘ (X ^ 2 + C (t29 : ZMod 89) * X + C 47) ::ₘ 0

lemma h_map_eightyNine :
    K28Cubic.h.map (Int.castRingHom (ZMod 89)) = eightyNineFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 89)) =
    (X - C (t29 : ZMod 89)) * ((X ^ 2 + C (t29 : ZMod 89) * X + C 47) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 89) K28Cubic.cubA = 7 by decide,
    show Int.castRingHom (ZMod 89) K28Cubic.cubC = 61 by decide]
  have hlin : (47 : ZMod 89) - 29 ^ 2 = 7 := by decide
  have hconst : -(29 : ZMod 89) * 47 = 61 := by decide
  have hlinC : (C (47 : ZMod 89) : (ZMod 89)[X]) - C (29 : ZMod 89) ^ 2 = C 7 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 89 → (ZMod 89)[X]) hlin
  have hconstC : -(C (29 : ZMod 89) : (ZMod 89)[X]) * C 47 = C 61 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 89 → (ZMod 89)[X]) hconst
  norm_num [t29]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t29 : ZMod 89) * X + C 47).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t29 : ZMod 89) * X + C 47).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 89,
    ¬ (X ^ 2 + C (t29 : ZMod 89) * X + C 47).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t29 : ZMod 89) * X + C 47) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_eightyNine :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 89))) = eightyNineFactors := by
  have hi : ∀ q ∈ eightyNineFactors, Irreducible q := by
    intro q hq
    simp only [eightyNineFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_eightyNine, normalizedFactors_prod_eq eightyNineFactors hi]
  simp only [eightyNineFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t29 : ZMod 89)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q29_mem : Q29.map (Int.castRingHom (ZMod 89)) ∈
    RingOfIntegers.monicFactorsMod theta 89 := by
  change Q29.map (Int.castRingHom (ZMod 89)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 89)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_eightyNine]
  simp [eightyNineFactors, Q29_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 89)) ∈
    RingOfIntegers.monicFactorsMod theta 89 := by
  change Qquad.map (Int.castRingHom (ZMod 89)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 89)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_eightyNine]
  simp [eightyNineFactors, Qquad_map]

noncomputable def prime29 : (Ideal.span {(89 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_eightyNine_dvd_exponent).symm ⟨Q29.map _, Q29_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(89 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_eightyNine_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime29_eq_span : prime29.1 = Ideal.span {(89 : 𝓞 K28Cubic.K), aeval theta Q29} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_eightyNine_dvd_exponent Q29_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(89 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_eightyNine_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t29 : ZMod 89)) ≠
    (X ^ 2 + C (t29 : ZMod 89) * X + C 47) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t29 : ZMod 89) : (ZMod 89)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime29_ramification : prime29.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime29]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_eightyNine_dvd_exponent Q29_mem, minpoly_theta, Q29_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_eightyNine, (monic_X_sub_C (t29 : ZMod 89)).normalize_eq_self]
  simp only [eightyNineFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_eightyNine_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_eightyNine, quadratic_monic.normalize_eq_self]
  simp only [eightyNineFactors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime29_inertia : prime29.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime29]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_eightyNine_dvd_exponent Q29_mem, Q29_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_eightyNine_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_eightyNine_eq :
    (Ideal.span {(89 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime29.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(89 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_eightyNine_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_eightyNine_dvd_exponent P' : (ZMod 89)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 89)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_eightyNine] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_eightyNine_dvd_exponent P' : (ZMod 89)[X]) = X - C (t29 : ZMod 89) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_eightyNine_dvd_exponent P' : (ZMod 89)[X]) =
            X ^ 2 + C (t29 : ZMod 89) * X + C 47 := by
      simpa [eightyNineFactors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime29 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_eightyNine_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime29, Q29_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_eightyNine_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime29.2
    · exact primeQuadratic.2

lemma prime29_ne_primeQuadratic : prime29.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime29 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(89 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_eightyNine_dvd_exponent z : (ZMod 89)[X])) hs
  have he' : Q29.map (Int.castRingHom (ZMod 89)) = Qquad.map (Int.castRingHom (ZMod 89)) := by
    simpa [prime29, primeQuadratic] using he
  rw [Q29_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime29 : prime29.1.absNorm = 89 := by
  letI : prime29.1.LiesOver (Ideal.span {(89 : ℤ)}) := prime29.2.2
  have h := Ideal.pow_inertiaDeg (89 : ℕ) prime29.1
  rw [prime29_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 89 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(89 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (89 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_eightyNine_isMaximal : (Ideal.span {(89 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (89 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (89 : ℤ))).isMaximal (by simp)

theorem scalar_eightyNine_factorization :
    Ideal.span {(89 : 𝓞 K28Cubic.K)} = prime29.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(89 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_eightyNine_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime29_ramification, primeQuadratic_ramification, prime29_ne_primeQuadratic] using hmap

noncomputable def v29 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime29.1
  isPrime := prime29.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime29.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre89 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v29]
def rawOriginalColumn89 : Fin 1 → Nat := ![28]
def rawTag89 : Fin 1 → Nat := ![3]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_eightyNine_class_relation :
    v29.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime29.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime29.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_eightyNine_factorization]
  exact ⟨89, rfl⟩

#print axioms Elkies28.K28RawSegment89.rawRoot3_is_root
#print axioms Elkies28.K28RawSegment89.primesOver_eightyNine_eq
#print axioms Elkies28.K28RawSegment89.absNorm_prime29
#print axioms Elkies28.K28RawSegment89.scalar_eightyNine_factorization
#print axioms Elkies28.K28RawSegment89.scalar_eightyNine_class_relation

end
end Elkies28.K28RawSegment89
