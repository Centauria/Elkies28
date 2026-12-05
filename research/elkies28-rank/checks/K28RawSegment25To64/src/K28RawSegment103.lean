import K28RawSegmentCommon

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment103

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 103) := ⟨by norm_num⟩

/-- Raw zero-based column 30 is `103 r32`; its translated root is 90. -/
def rawRoot32 : ZMod 103 := 32
def t90 : ℤ := 90

lemma rawRoot32_model_change :
    -((K28Cubic.c1 : ZMod 103) * rawRoot32 + (K28Cubic.k : ZMod 103)) = t90 := by decide
lemma hEval_t90 : hEval 103 t90 = 0 := by decide
lemma c1_oneHundredThree_ne_zero : (K28Cubic.c1 : ZMod 103) ≠ 0 := by decide

theorem rawRoot32_is_root : rawEval 103 rawRoot32 = 0 :=
  rawRoot_is_root 103 rawRoot32 t90 rawRoot32_model_change hEval_t90 c1_oneHundredThree_ne_zero

theorem not_oneHundredThree_dvd_exponent : ¬ 103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q90 : ℤ[X] := X - C t90
def Qquad : ℤ[X] := X ^ 2 + C t90 * X + C 76

lemma Q90_map : Q90.map (Int.castRingHom (ZMod 103)) = X - C (t90 : ZMod 103) := by simp [Q90]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 103)) =
    X ^ 2 + C (t90 : ZMod 103) * X + C 76 := by simp [Qquad, C_ofNat]

def oneHundredThreeFactors : Multiset ((ZMod 103)[X]) :=
  (X - C (t90 : ZMod 103)) ::ₘ (X ^ 2 + C (t90 : ZMod 103) * X + C 76) ::ₘ 0

lemma h_map_oneHundredThree :
    K28Cubic.h.map (Int.castRingHom (ZMod 103)) = oneHundredThreeFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 103)) =
    (X - C (t90 : ZMod 103)) * ((X ^ 2 + C (t90 : ZMod 103) * X + C 76) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 103) K28Cubic.cubA = 10 by decide,
    show Int.castRingHom (ZMod 103) K28Cubic.cubC = 61 by decide]
  have hlin : (76 : ZMod 103) - 90 ^ 2 = 10 := by decide
  have hconst : -(90 : ZMod 103) * 76 = 61 := by decide
  have hlinC : (C (76 : ZMod 103) : (ZMod 103)[X]) - C (90 : ZMod 103) ^ 2 = C 10 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 103 → (ZMod 103)[X]) hlin
  have hconstC : -(C (90 : ZMod 103) : (ZMod 103)[X]) * C 76 = C 61 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 103 → (ZMod 103)[X]) hconst
  norm_num [t90]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t90 : ZMod 103) * X + C 76).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t90 : ZMod 103) * X + C 76).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 103,
    ¬ (X ^ 2 + C (t90 : ZMod 103) * X + C 76).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t90 : ZMod 103) * X + C 76) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_oneHundredThree :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 103))) = oneHundredThreeFactors := by
  have hi : ∀ q ∈ oneHundredThreeFactors, Irreducible q := by
    intro q hq
    simp only [oneHundredThreeFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_oneHundredThree, normalizedFactors_prod_eq oneHundredThreeFactors hi]
  simp only [oneHundredThreeFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t90 : ZMod 103)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q90_mem : Q90.map (Int.castRingHom (ZMod 103)) ∈
    RingOfIntegers.monicFactorsMod theta 103 := by
  change Q90.map (Int.castRingHom (ZMod 103)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 103)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredThree]
  simp [oneHundredThreeFactors, Q90_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 103)) ∈
    RingOfIntegers.monicFactorsMod theta 103 := by
  change Qquad.map (Int.castRingHom (ZMod 103)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 103)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredThree]
  simp [oneHundredThreeFactors, Qquad_map]

noncomputable def prime90 : (Ideal.span {(103 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredThree_dvd_exponent).symm ⟨Q90.map _, Q90_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(103 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredThree_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime90_eq_span : prime90.1 = Ideal.span {(103 : 𝓞 K28Cubic.K), aeval theta Q90} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredThree_dvd_exponent Q90_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(103 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredThree_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t90 : ZMod 103)) ≠
    (X ^ 2 + C (t90 : ZMod 103) * X + C 76) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t90 : ZMod 103) : (ZMod 103)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime90_ramification : prime90.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime90]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredThree_dvd_exponent Q90_mem, minpoly_theta, Q90_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_oneHundredThree, (monic_X_sub_C (t90 : ZMod 103)).normalize_eq_self]
  simp only [oneHundredThreeFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredThree_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_oneHundredThree, quadratic_monic.normalize_eq_self]
  simp only [oneHundredThreeFactors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime90_inertia : prime90.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime90]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredThree_dvd_exponent Q90_mem, Q90_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredThree_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_oneHundredThree_eq :
    (Ideal.span {(103 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime90.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(103 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredThree_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredThree_dvd_exponent P' : (ZMod 103)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 103)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_oneHundredThree] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_oneHundredThree_dvd_exponent P' : (ZMod 103)[X]) = X - C (t90 : ZMod 103) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredThree_dvd_exponent P' : (ZMod 103)[X]) =
            X ^ 2 + C (t90 : ZMod 103) * X + C 76 := by
      simpa [oneHundredThreeFactors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime90 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredThree_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime90, Q90_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredThree_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime90.2
    · exact primeQuadratic.2

lemma prime90_ne_primeQuadratic : prime90.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime90 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(103 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredThree_dvd_exponent z : (ZMod 103)[X])) hs
  have he' : Q90.map (Int.castRingHom (ZMod 103)) = Qquad.map (Int.castRingHom (ZMod 103)) := by
    simpa [prime90, primeQuadratic] using he
  rw [Q90_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime90 : prime90.1.absNorm = 103 := by
  letI : prime90.1.LiesOver (Ideal.span {(103 : ℤ)}) := prime90.2.2
  have h := Ideal.pow_inertiaDeg (103 : ℕ) prime90.1
  rw [prime90_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 103 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(103 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (103 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_oneHundredThree_isMaximal : (Ideal.span {(103 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (103 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (103 : ℤ))).isMaximal (by simp)

theorem scalar_oneHundredThree_factorization :
    Ideal.span {(103 : 𝓞 K28Cubic.K)} = prime90.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(103 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_oneHundredThree_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime90_ramification, primeQuadratic_ramification, prime90_ne_primeQuadratic] using hmap

noncomputable def v90 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime90.1
  isPrime := prime90.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime90.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre103 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v90]
def rawOriginalColumn103 : Fin 1 → Nat := ![30]
def rawTag103 : Fin 1 → Nat := ![32]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_oneHundredThree_class_relation :
    v90.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime90.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime90.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_oneHundredThree_factorization]
  exact ⟨103, rfl⟩

#print axioms Elkies28.K28RawSegment103.rawRoot32_is_root
#print axioms Elkies28.K28RawSegment103.primesOver_oneHundredThree_eq
#print axioms Elkies28.K28RawSegment103.absNorm_prime90
#print axioms Elkies28.K28RawSegment103.scalar_oneHundredThree_factorization
#print axioms Elkies28.K28RawSegment103.scalar_oneHundredThree_class_relation

end
end Elkies28.K28RawSegment103
