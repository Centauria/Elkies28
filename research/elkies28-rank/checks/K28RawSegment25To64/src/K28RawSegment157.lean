import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment157

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 157) := ⟨by norm_num⟩

/-- Raw zero-based column 42 is `157 r93`; its translated root is 49. -/
def rawRoot93 : ZMod 157 := 93
def t49 : ℤ := 49

lemma rawRoot93_model_change :
    -((K28Cubic.c1 : ZMod 157) * rawRoot93 + (K28Cubic.k : ZMod 157)) = t49 := by decide
lemma hEval_t49 : hEval 157 t49 = 0 := by decide
lemma c1_p157_ne_zero : (K28Cubic.c1 : ZMod 157) ≠ 0 := by decide

theorem rawRoot93_is_root : rawEval 157 rawRoot93 = 0 :=
  rawRoot_is_root 157 rawRoot93 t49 rawRoot93_model_change hEval_t49 c1_p157_ne_zero

theorem not_p157_dvd_exponent : ¬ 157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q49 : ℤ[X] := X - C t49
def Qquad : ℤ[X] := X ^ 2 + C t49 * X + C 119

lemma Q49_map : Q49.map (Int.castRingHom (ZMod 157)) = X - C (t49 : ZMod 157) := by simp [Q49]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 157)) =
    X ^ 2 + C (t49 : ZMod 157) * X + C 119 := by simp [Qquad, C_ofNat]

def p157Factors : Multiset ((ZMod 157)[X]) :=
  (X - C (t49 : ZMod 157)) ::ₘ (X ^ 2 + C (t49 : ZMod 157) * X + C 119) ::ₘ 0

lemma h_map_p157 :
    K28Cubic.h.map (Int.castRingHom (ZMod 157)) = p157Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 157)) =
    (X - C (t49 : ZMod 157)) * ((X ^ 2 + C (t49 : ZMod 157) * X + C 119) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 157) K28Cubic.cubA = 73 by decide,
    show Int.castRingHom (ZMod 157) K28Cubic.cubC = 135 by decide]
  have hlin : (119 : ZMod 157) - 49 ^ 2 = 73 := by decide
  have hconst : -(49 : ZMod 157) * 119 = 135 := by decide
  have hlinC : (C (119 : ZMod 157) : (ZMod 157)[X]) - C (49 : ZMod 157) ^ 2 = C 73 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 157 → (ZMod 157)[X]) hlin
  have hconstC : -(C (49 : ZMod 157) : (ZMod 157)[X]) * C 119 = C 135 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 157 → (ZMod 157)[X]) hconst
  norm_num [t49]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t49 : ZMod 157) * X + C 119).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t49 : ZMod 157) * X + C 119).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 157,
    ¬ (X ^ 2 + C (t49 : ZMod 157) * X + C 119).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t49 : ZMod 157) * X + C 119) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p157 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 157))) = p157Factors := by
  have hi : ∀ q ∈ p157Factors, Irreducible q := by
    intro q hq
    simp only [p157Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p157, normalizedFactors_prod_eq p157Factors hi]
  simp only [p157Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t49 : ZMod 157)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q49_mem : Q49.map (Int.castRingHom (ZMod 157)) ∈
    RingOfIntegers.monicFactorsMod theta 157 := by
  change Q49.map (Int.castRingHom (ZMod 157)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 157)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p157]
  simp [p157Factors, Q49_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 157)) ∈
    RingOfIntegers.monicFactorsMod theta 157 := by
  change Qquad.map (Int.castRingHom (ZMod 157)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 157)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p157]
  simp [p157Factors, Qquad_map]

noncomputable def prime49 : (Ideal.span {(157 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p157_dvd_exponent).symm ⟨Q49.map _, Q49_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(157 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p157_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime49_eq_span : prime49.1 = Ideal.span {(157 : 𝓞 K28Cubic.K), aeval theta Q49} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p157_dvd_exponent Q49_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(157 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p157_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t49 : ZMod 157)) ≠
    (X ^ 2 + C (t49 : ZMod 157) * X + C 119) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t49 : ZMod 157) : (ZMod 157)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime49_ramification : prime49.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime49]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p157_dvd_exponent Q49_mem, minpoly_theta, Q49_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p157, (monic_X_sub_C (t49 : ZMod 157)).normalize_eq_self]
  simp only [p157Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p157_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p157, quadratic_monic.normalize_eq_self]
  simp only [p157Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime49_inertia : prime49.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime49]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p157_dvd_exponent Q49_mem, Q49_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p157_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p157_eq :
    (Ideal.span {(157 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime49.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(157 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p157_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p157_dvd_exponent P' : (ZMod 157)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 157)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p157] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p157_dvd_exponent P' : (ZMod 157)[X]) = X - C (t49 : ZMod 157) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p157_dvd_exponent P' : (ZMod 157)[X]) =
            X ^ 2 + C (t49 : ZMod 157) * X + C 119 := by
      simpa [p157Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime49 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p157_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime49, Q49_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p157_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime49.2
    · exact primeQuadratic.2

lemma prime49_ne_primeQuadratic : prime49.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime49 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(157 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p157_dvd_exponent z : (ZMod 157)[X])) hs
  have he' : Q49.map (Int.castRingHom (ZMod 157)) = Qquad.map (Int.castRingHom (ZMod 157)) := by
    simpa [prime49, primeQuadratic] using he
  rw [Q49_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime49 : prime49.1.absNorm = 157 := by
  letI : prime49.1.LiesOver (Ideal.span {(157 : ℤ)}) := prime49.2.2
  have h := Ideal.pow_inertiaDeg (157 : ℕ) prime49.1
  rw [prime49_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 157 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(157 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (157 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p157_isMaximal : (Ideal.span {(157 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (157 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (157 : ℤ))).isMaximal (by simp)

theorem scalar_p157_factorization :
    Ideal.span {(157 : 𝓞 K28Cubic.K)} = prime49.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(157 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p157_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime49_ramification, primeQuadratic_ramification, prime49_ne_primeQuadratic] using hmap

noncomputable def v49 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime49.1
  isPrime := prime49.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime49.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre157 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v49]
def rawOriginalColumn157 : Fin 1 → Nat := ![42]
def rawTag157 : Fin 1 → Nat := ![93]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p157_class_relation :
    v49.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime49.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime49.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p157_factorization]
  exact ⟨157, rfl⟩

#print axioms Elkies28.K28RawSegment157.rawRoot93_is_root
#print axioms Elkies28.K28RawSegment157.primesOver_p157_eq
#print axioms Elkies28.K28RawSegment157.absNorm_prime49
#print axioms Elkies28.K28RawSegment157.scalar_p157_factorization
#print axioms Elkies28.K28RawSegment157.scalar_p157_class_relation

end
end Elkies28.K28RawSegment157
