import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment181

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 181) := ⟨by norm_num⟩

/-- Raw zero-based column 45 is `181 r91`; its translated root is 135. -/
def rawRoot91 : ZMod 181 := 91
def t135 : ℤ := 135

lemma rawRoot91_model_change :
    -((K28Cubic.c1 : ZMod 181) * rawRoot91 + (K28Cubic.k : ZMod 181)) = t135 := by decide
lemma hEval_t135 : hEval 181 t135 = 0 := by decide
lemma c1_p181_ne_zero : (K28Cubic.c1 : ZMod 181) ≠ 0 := by decide

theorem rawRoot91_is_root : rawEval 181 rawRoot91 = 0 :=
  rawRoot_is_root 181 rawRoot91 t135 rawRoot91_model_change hEval_t135 c1_p181_ne_zero

theorem not_p181_dvd_exponent : ¬ 181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q135 : ℤ[X] := X - C t135
def Qquad : ℤ[X] := X ^ 2 + C t135 * X + C 76

lemma Q135_map : Q135.map (Int.castRingHom (ZMod 181)) = X - C (t135 : ZMod 181) := by simp [Q135]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 181)) =
    X ^ 2 + C (t135 : ZMod 181) * X + C 76 := by simp [Qquad, C_ofNat]

def p181Factors : Multiset ((ZMod 181)[X]) :=
  (X - C (t135 : ZMod 181)) ::ₘ (X ^ 2 + C (t135 : ZMod 181) * X + C 76) ::ₘ 0

lemma h_map_p181 :
    K28Cubic.h.map (Int.castRingHom (ZMod 181)) = p181Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 181)) =
    (X - C (t135 : ZMod 181)) * ((X ^ 2 + C (t135 : ZMod 181) * X + C 76) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 181) K28Cubic.cubA = 132 by decide,
    show Int.castRingHom (ZMod 181) K28Cubic.cubC = 57 by decide]
  have hlin : (76 : ZMod 181) - 135 ^ 2 = 132 := by decide
  have hconst : -(135 : ZMod 181) * 76 = 57 := by decide
  have hlinC : (C (76 : ZMod 181) : (ZMod 181)[X]) - C (135 : ZMod 181) ^ 2 = C 132 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 181 → (ZMod 181)[X]) hlin
  have hconstC : -(C (135 : ZMod 181) : (ZMod 181)[X]) * C 76 = C 57 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 181 → (ZMod 181)[X]) hconst
  norm_num [t135]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t135 : ZMod 181) * X + C 76).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t135 : ZMod 181) * X + C 76).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 181,
    ¬ (X ^ 2 + C (t135 : ZMod 181) * X + C 76).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t135 : ZMod 181) * X + C 76) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p181 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 181))) = p181Factors := by
  have hi : ∀ q ∈ p181Factors, Irreducible q := by
    intro q hq
    simp only [p181Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p181, normalizedFactors_prod_eq p181Factors hi]
  simp only [p181Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t135 : ZMod 181)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q135_mem : Q135.map (Int.castRingHom (ZMod 181)) ∈
    RingOfIntegers.monicFactorsMod theta 181 := by
  change Q135.map (Int.castRingHom (ZMod 181)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 181)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p181]
  simp [p181Factors, Q135_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 181)) ∈
    RingOfIntegers.monicFactorsMod theta 181 := by
  change Qquad.map (Int.castRingHom (ZMod 181)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 181)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p181]
  simp [p181Factors, Qquad_map]

noncomputable def prime135 : (Ideal.span {(181 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p181_dvd_exponent).symm ⟨Q135.map _, Q135_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(181 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p181_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime135_eq_span : prime135.1 = Ideal.span {(181 : 𝓞 K28Cubic.K), aeval theta Q135} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p181_dvd_exponent Q135_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(181 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p181_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t135 : ZMod 181)) ≠
    (X ^ 2 + C (t135 : ZMod 181) * X + C 76) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t135 : ZMod 181) : (ZMod 181)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime135_ramification : prime135.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime135]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p181_dvd_exponent Q135_mem, minpoly_theta, Q135_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p181, (monic_X_sub_C (t135 : ZMod 181)).normalize_eq_self]
  simp only [p181Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p181_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p181, quadratic_monic.normalize_eq_self]
  simp only [p181Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime135_inertia : prime135.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime135]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p181_dvd_exponent Q135_mem, Q135_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p181_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p181_eq :
    (Ideal.span {(181 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime135.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(181 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p181_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p181_dvd_exponent P' : (ZMod 181)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 181)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p181] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p181_dvd_exponent P' : (ZMod 181)[X]) = X - C (t135 : ZMod 181) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p181_dvd_exponent P' : (ZMod 181)[X]) =
            X ^ 2 + C (t135 : ZMod 181) * X + C 76 := by
      simpa [p181Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime135 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p181_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime135, Q135_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p181_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime135.2
    · exact primeQuadratic.2

lemma prime135_ne_primeQuadratic : prime135.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime135 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(181 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p181_dvd_exponent z : (ZMod 181)[X])) hs
  have he' : Q135.map (Int.castRingHom (ZMod 181)) = Qquad.map (Int.castRingHom (ZMod 181)) := by
    simpa [prime135, primeQuadratic] using he
  rw [Q135_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime135 : prime135.1.absNorm = 181 := by
  letI : prime135.1.LiesOver (Ideal.span {(181 : ℤ)}) := prime135.2.2
  have h := Ideal.pow_inertiaDeg (181 : ℕ) prime135.1
  rw [prime135_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 181 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(181 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (181 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p181_isMaximal : (Ideal.span {(181 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (181 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (181 : ℤ))).isMaximal (by simp)

theorem scalar_p181_factorization :
    Ideal.span {(181 : 𝓞 K28Cubic.K)} = prime135.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(181 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p181_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime135_ramification, primeQuadratic_ramification, prime135_ne_primeQuadratic] using hmap

noncomputable def v135 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime135.1
  isPrime := prime135.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime135.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre181 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v135]
def rawOriginalColumn181 : Fin 1 → Nat := ![45]
def rawTag181 : Fin 1 → Nat := ![91]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p181_class_relation :
    v135.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime135.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime135.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p181_factorization]
  exact ⟨181, rfl⟩

#print axioms Elkies28.K28RawSegment181.rawRoot91_is_root
#print axioms Elkies28.K28RawSegment181.primesOver_p181_eq
#print axioms Elkies28.K28RawSegment181.absNorm_prime135
#print axioms Elkies28.K28RawSegment181.scalar_p181_factorization
#print axioms Elkies28.K28RawSegment181.scalar_p181_class_relation

end
end Elkies28.K28RawSegment181
