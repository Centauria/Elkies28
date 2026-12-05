import K28RawSegmentCommon

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment109

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 109) := ⟨by norm_num⟩

/-- Raw zero-based column 34 is `109 r97`; its translated root is 92. -/
def rawRoot97 : ZMod 109 := 97
def t92 : ℤ := 92

lemma rawRoot97_model_change :
    -((K28Cubic.c1 : ZMod 109) * rawRoot97 + (K28Cubic.k : ZMod 109)) = t92 := by decide
lemma hEval_t92 : hEval 109 t92 = 0 := by decide
lemma c1_oneHundredNine_ne_zero : (K28Cubic.c1 : ZMod 109) ≠ 0 := by decide

theorem rawRoot97_is_root : rawEval 109 rawRoot97 = 0 :=
  rawRoot_is_root 109 rawRoot97 t92 rawRoot97_model_change hEval_t92 c1_oneHundredNine_ne_zero

theorem not_oneHundredNine_dvd_exponent : ¬ 109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q92 : ℤ[X] := X - C t92
def Qquad : ℤ[X] := X ^ 2 + C t92 * X + C 63

lemma Q92_map : Q92.map (Int.castRingHom (ZMod 109)) = X - C (t92 : ZMod 109) := by simp [Q92]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 109)) =
    X ^ 2 + C (t92 : ZMod 109) * X + C 63 := by simp [Qquad, C_ofNat]

def oneHundredNineFactors : Multiset ((ZMod 109)[X]) :=
  (X - C (t92 : ZMod 109)) ::ₘ (X ^ 2 + C (t92 : ZMod 109) * X + C 63) ::ₘ 0

lemma h_map_oneHundredNine :
    K28Cubic.h.map (Int.castRingHom (ZMod 109)) = oneHundredNineFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 109)) =
    (X - C (t92 : ZMod 109)) * ((X ^ 2 + C (t92 : ZMod 109) * X + C 63) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 109) K28Cubic.cubA = 101 by decide,
    show Int.castRingHom (ZMod 109) K28Cubic.cubC = 90 by decide]
  have hlin : (63 : ZMod 109) - 92 ^ 2 = 101 := by decide
  have hconst : -(92 : ZMod 109) * 63 = 90 := by decide
  have hlinC : (C (63 : ZMod 109) : (ZMod 109)[X]) - C (92 : ZMod 109) ^ 2 = C 101 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 109 → (ZMod 109)[X]) hlin
  have hconstC : -(C (92 : ZMod 109) : (ZMod 109)[X]) * C 63 = C 90 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 109 → (ZMod 109)[X]) hconst
  norm_num [t92]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t92 : ZMod 109) * X + C 63).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t92 : ZMod 109) * X + C 63).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 109,
    ¬ (X ^ 2 + C (t92 : ZMod 109) * X + C 63).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t92 : ZMod 109) * X + C 63) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_oneHundredNine :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 109))) = oneHundredNineFactors := by
  have hi : ∀ q ∈ oneHundredNineFactors, Irreducible q := by
    intro q hq
    simp only [oneHundredNineFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_oneHundredNine, normalizedFactors_prod_eq oneHundredNineFactors hi]
  simp only [oneHundredNineFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t92 : ZMod 109)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q92_mem : Q92.map (Int.castRingHom (ZMod 109)) ∈
    RingOfIntegers.monicFactorsMod theta 109 := by
  change Q92.map (Int.castRingHom (ZMod 109)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 109)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredNine]
  simp [oneHundredNineFactors, Q92_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 109)) ∈
    RingOfIntegers.monicFactorsMod theta 109 := by
  change Qquad.map (Int.castRingHom (ZMod 109)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 109)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredNine]
  simp [oneHundredNineFactors, Qquad_map]

noncomputable def prime92 : (Ideal.span {(109 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredNine_dvd_exponent).symm ⟨Q92.map _, Q92_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(109 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredNine_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime92_eq_span : prime92.1 = Ideal.span {(109 : 𝓞 K28Cubic.K), aeval theta Q92} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredNine_dvd_exponent Q92_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(109 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredNine_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t92 : ZMod 109)) ≠
    (X ^ 2 + C (t92 : ZMod 109) * X + C 63) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t92 : ZMod 109) : (ZMod 109)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime92_ramification : prime92.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime92]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredNine_dvd_exponent Q92_mem, minpoly_theta, Q92_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_oneHundredNine, (monic_X_sub_C (t92 : ZMod 109)).normalize_eq_self]
  simp only [oneHundredNineFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredNine_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_oneHundredNine, quadratic_monic.normalize_eq_self]
  simp only [oneHundredNineFactors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime92_inertia : prime92.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime92]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredNine_dvd_exponent Q92_mem, Q92_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredNine_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_oneHundredNine_eq :
    (Ideal.span {(109 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime92.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(109 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredNine_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredNine_dvd_exponent P' : (ZMod 109)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 109)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_oneHundredNine] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_oneHundredNine_dvd_exponent P' : (ZMod 109)[X]) = X - C (t92 : ZMod 109) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredNine_dvd_exponent P' : (ZMod 109)[X]) =
            X ^ 2 + C (t92 : ZMod 109) * X + C 63 := by
      simpa [oneHundredNineFactors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime92 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredNine_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime92, Q92_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredNine_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime92.2
    · exact primeQuadratic.2

lemma prime92_ne_primeQuadratic : prime92.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime92 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(109 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredNine_dvd_exponent z : (ZMod 109)[X])) hs
  have he' : Q92.map (Int.castRingHom (ZMod 109)) = Qquad.map (Int.castRingHom (ZMod 109)) := by
    simpa [prime92, primeQuadratic] using he
  rw [Q92_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime92 : prime92.1.absNorm = 109 := by
  letI : prime92.1.LiesOver (Ideal.span {(109 : ℤ)}) := prime92.2.2
  have h := Ideal.pow_inertiaDeg (109 : ℕ) prime92.1
  rw [prime92_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 109 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(109 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (109 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_oneHundredNine_isMaximal : (Ideal.span {(109 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (109 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (109 : ℤ))).isMaximal (by simp)

theorem scalar_oneHundredNine_factorization :
    Ideal.span {(109 : 𝓞 K28Cubic.K)} = prime92.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(109 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_oneHundredNine_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime92_ramification, primeQuadratic_ramification, prime92_ne_primeQuadratic] using hmap

noncomputable def v92 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime92.1
  isPrime := prime92.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime92.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre109 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v92]
def rawOriginalColumn109 : Fin 1 → Nat := ![34]
def rawTag109 : Fin 1 → Nat := ![97]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_oneHundredNine_class_relation :
    v92.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime92.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime92.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_oneHundredNine_factorization]
  exact ⟨109, rfl⟩

#print axioms Elkies28.K28RawSegment109.rawRoot97_is_root
#print axioms Elkies28.K28RawSegment109.primesOver_oneHundredNine_eq
#print axioms Elkies28.K28RawSegment109.absNorm_prime92
#print axioms Elkies28.K28RawSegment109.scalar_oneHundredNine_factorization
#print axioms Elkies28.K28RawSegment109.scalar_oneHundredNine_class_relation

end
end Elkies28.K28RawSegment109
