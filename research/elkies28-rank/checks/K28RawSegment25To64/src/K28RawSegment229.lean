import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment229

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 229) := ⟨by norm_num⟩

/-- Raw zero-based column 52 is `229 r45`; its translated root is 31. -/
def rawRoot45 : ZMod 229 := 45
def t31 : ℤ := 31

lemma rawRoot45_model_change :
    -((K28Cubic.c1 : ZMod 229) * rawRoot45 + (K28Cubic.k : ZMod 229)) = t31 := by decide
lemma hEval_t31 : hEval 229 t31 = 0 := by decide
lemma c1_p229_ne_zero : (K28Cubic.c1 : ZMod 229) ≠ 0 := by decide

theorem rawRoot45_is_root : rawEval 229 rawRoot45 = 0 :=
  rawRoot_is_root 229 rawRoot45 t31 rawRoot45_model_change hEval_t31 c1_p229_ne_zero

theorem not_p229_dvd_exponent : ¬ 229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q31 : ℤ[X] := X - C t31
def Qquad : ℤ[X] := X ^ 2 + C t31 * X + C 69

lemma Q31_map : Q31.map (Int.castRingHom (ZMod 229)) = X - C (t31 : ZMod 229) := by simp [Q31]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 229)) =
    X ^ 2 + C (t31 : ZMod 229) * X + C 69 := by simp [Qquad, C_ofNat]

def p229Factors : Multiset ((ZMod 229)[X]) :=
  (X - C (t31 : ZMod 229)) ::ₘ (X ^ 2 + C (t31 : ZMod 229) * X + C 69) ::ₘ 0

lemma h_map_p229 :
    K28Cubic.h.map (Int.castRingHom (ZMod 229)) = p229Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 229)) =
    (X - C (t31 : ZMod 229)) * ((X ^ 2 + C (t31 : ZMod 229) * X + C 69) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 229) K28Cubic.cubA = 24 by decide,
    show Int.castRingHom (ZMod 229) K28Cubic.cubC = 151 by decide]
  have hlin : (69 : ZMod 229) - 31 ^ 2 = 24 := by decide
  have hconst : -(31 : ZMod 229) * 69 = 151 := by decide
  have hlinC : (C (69 : ZMod 229) : (ZMod 229)[X]) - C (31 : ZMod 229) ^ 2 = C 24 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 229 → (ZMod 229)[X]) hlin
  have hconstC : -(C (31 : ZMod 229) : (ZMod 229)[X]) * C 69 = C 151 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 229 → (ZMod 229)[X]) hconst
  norm_num [t31]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t31 : ZMod 229) * X + C 69).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t31 : ZMod 229) * X + C 69).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 229,
    ¬ (X ^ 2 + C (t31 : ZMod 229) * X + C 69).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t31 : ZMod 229) * X + C 69) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p229 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 229))) = p229Factors := by
  have hi : ∀ q ∈ p229Factors, Irreducible q := by
    intro q hq
    simp only [p229Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p229, normalizedFactors_prod_eq p229Factors hi]
  simp only [p229Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t31 : ZMod 229)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q31_mem : Q31.map (Int.castRingHom (ZMod 229)) ∈
    RingOfIntegers.monicFactorsMod theta 229 := by
  change Q31.map (Int.castRingHom (ZMod 229)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 229)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p229]
  simp [p229Factors, Q31_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 229)) ∈
    RingOfIntegers.monicFactorsMod theta 229 := by
  change Qquad.map (Int.castRingHom (ZMod 229)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 229)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p229]
  simp [p229Factors, Qquad_map]

noncomputable def prime31 : (Ideal.span {(229 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p229_dvd_exponent).symm ⟨Q31.map _, Q31_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(229 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p229_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime31_eq_span : prime31.1 = Ideal.span {(229 : 𝓞 K28Cubic.K), aeval theta Q31} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p229_dvd_exponent Q31_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(229 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p229_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t31 : ZMod 229)) ≠
    (X ^ 2 + C (t31 : ZMod 229) * X + C 69) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t31 : ZMod 229) : (ZMod 229)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime31_ramification : prime31.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime31]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p229_dvd_exponent Q31_mem, minpoly_theta, Q31_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p229, (monic_X_sub_C (t31 : ZMod 229)).normalize_eq_self]
  simp only [p229Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p229_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p229, quadratic_monic.normalize_eq_self]
  simp only [p229Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime31_inertia : prime31.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime31]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p229_dvd_exponent Q31_mem, Q31_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p229_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p229_eq :
    (Ideal.span {(229 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime31.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(229 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p229_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p229_dvd_exponent P' : (ZMod 229)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 229)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p229] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p229_dvd_exponent P' : (ZMod 229)[X]) = X - C (t31 : ZMod 229) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p229_dvd_exponent P' : (ZMod 229)[X]) =
            X ^ 2 + C (t31 : ZMod 229) * X + C 69 := by
      simpa [p229Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime31 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p229_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime31, Q31_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p229_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime31.2
    · exact primeQuadratic.2

lemma prime31_ne_primeQuadratic : prime31.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime31 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(229 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p229_dvd_exponent z : (ZMod 229)[X])) hs
  have he' : Q31.map (Int.castRingHom (ZMod 229)) = Qquad.map (Int.castRingHom (ZMod 229)) := by
    simpa [prime31, primeQuadratic] using he
  rw [Q31_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime31 : prime31.1.absNorm = 229 := by
  letI : prime31.1.LiesOver (Ideal.span {(229 : ℤ)}) := prime31.2.2
  have h := Ideal.pow_inertiaDeg (229 : ℕ) prime31.1
  rw [prime31_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 229 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(229 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (229 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p229_isMaximal : (Ideal.span {(229 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (229 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (229 : ℤ))).isMaximal (by simp)

theorem scalar_p229_factorization :
    Ideal.span {(229 : 𝓞 K28Cubic.K)} = prime31.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(229 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p229_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime31_ramification, primeQuadratic_ramification, prime31_ne_primeQuadratic] using hmap

noncomputable def v31 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime31.1
  isPrime := prime31.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime31.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre229 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v31]
def rawOriginalColumn229 : Fin 1 → Nat := ![52]
def rawTag229 : Fin 1 → Nat := ![45]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p229_class_relation :
    v31.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime31.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime31.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p229_factorization]
  exact ⟨229, rfl⟩

#print axioms Elkies28.K28RawSegment229.rawRoot45_is_root
#print axioms Elkies28.K28RawSegment229.primesOver_p229_eq
#print axioms Elkies28.K28RawSegment229.absNorm_prime31
#print axioms Elkies28.K28RawSegment229.scalar_p229_factorization
#print axioms Elkies28.K28RawSegment229.scalar_p229_class_relation

end
end Elkies28.K28RawSegment229
