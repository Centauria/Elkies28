import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment227

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 227) := ⟨by norm_num⟩

/-- Raw zero-based column 51 is `227 r117`; its translated root is 138. -/
def rawRoot117 : ZMod 227 := 117
def t138 : ℤ := 138

lemma rawRoot117_model_change :
    -((K28Cubic.c1 : ZMod 227) * rawRoot117 + (K28Cubic.k : ZMod 227)) = t138 := by decide
lemma hEval_t138 : hEval 227 t138 = 0 := by decide
lemma c1_p227_ne_zero : (K28Cubic.c1 : ZMod 227) ≠ 0 := by decide

theorem rawRoot117_is_root : rawEval 227 rawRoot117 = 0 :=
  rawRoot_is_root 227 rawRoot117 t138 rawRoot117_model_change hEval_t138 c1_p227_ne_zero

theorem not_p227_dvd_exponent : ¬ 227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q138 : ℤ[X] := X - C t138
def Qquad : ℤ[X] := X ^ 2 + C t138 * X + C 176

lemma Q138_map : Q138.map (Int.castRingHom (ZMod 227)) = X - C (t138 : ZMod 227) := by simp [Q138]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 227)) =
    X ^ 2 + C (t138 : ZMod 227) * X + C 176 := by simp [Qquad, C_ofNat]

def p227Factors : Multiset ((ZMod 227)[X]) :=
  (X - C (t138 : ZMod 227)) ::ₘ (X ^ 2 + C (t138 : ZMod 227) * X + C 176) ::ₘ 0

lemma h_map_p227 :
    K28Cubic.h.map (Int.castRingHom (ZMod 227)) = p227Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 227)) =
    (X - C (t138 : ZMod 227)) * ((X ^ 2 + C (t138 : ZMod 227) * X + C 176) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 227) K28Cubic.cubA = 200 by decide,
    show Int.castRingHom (ZMod 227) K28Cubic.cubC = 1 by decide]
  have hlin : (176 : ZMod 227) - 138 ^ 2 = 200 := by decide
  have hconst : -(138 : ZMod 227) * 176 = 1 := by decide
  have hlinC : (C (176 : ZMod 227) : (ZMod 227)[X]) - C (138 : ZMod 227) ^ 2 = C 200 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 227 → (ZMod 227)[X]) hlin
  have hconstC : -(C (138 : ZMod 227) : (ZMod 227)[X]) * C 176 = C 1 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 227 → (ZMod 227)[X]) hconst
  norm_num [t138]
  rw [show (1 : (ZMod 227)[X]) = C 1 from C_1.symm]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t138 : ZMod 227) * X + C 176).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t138 : ZMod 227) * X + C 176).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 227,
    ¬ (X ^ 2 + C (t138 : ZMod 227) * X + C 176).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t138 : ZMod 227) * X + C 176) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p227 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 227))) = p227Factors := by
  have hi : ∀ q ∈ p227Factors, Irreducible q := by
    intro q hq
    simp only [p227Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p227, normalizedFactors_prod_eq p227Factors hi]
  simp only [p227Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t138 : ZMod 227)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q138_mem : Q138.map (Int.castRingHom (ZMod 227)) ∈
    RingOfIntegers.monicFactorsMod theta 227 := by
  change Q138.map (Int.castRingHom (ZMod 227)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 227)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p227]
  simp [p227Factors, Q138_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 227)) ∈
    RingOfIntegers.monicFactorsMod theta 227 := by
  change Qquad.map (Int.castRingHom (ZMod 227)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 227)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p227]
  simp [p227Factors, Qquad_map]

noncomputable def prime138 : (Ideal.span {(227 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p227_dvd_exponent).symm ⟨Q138.map _, Q138_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(227 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p227_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime138_eq_span : prime138.1 = Ideal.span {(227 : 𝓞 K28Cubic.K), aeval theta Q138} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p227_dvd_exponent Q138_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(227 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p227_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t138 : ZMod 227)) ≠
    (X ^ 2 + C (t138 : ZMod 227) * X + C 176) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t138 : ZMod 227) : (ZMod 227)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime138_ramification : prime138.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime138]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p227_dvd_exponent Q138_mem, minpoly_theta, Q138_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p227, (monic_X_sub_C (t138 : ZMod 227)).normalize_eq_self]
  simp only [p227Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p227_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p227, quadratic_monic.normalize_eq_self]
  simp only [p227Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime138_inertia : prime138.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime138]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p227_dvd_exponent Q138_mem, Q138_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p227_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p227_eq :
    (Ideal.span {(227 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime138.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(227 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p227_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p227_dvd_exponent P' : (ZMod 227)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 227)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p227] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p227_dvd_exponent P' : (ZMod 227)[X]) = X - C (t138 : ZMod 227) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p227_dvd_exponent P' : (ZMod 227)[X]) =
            X ^ 2 + C (t138 : ZMod 227) * X + C 176 := by
      simpa [p227Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime138 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p227_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime138, Q138_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p227_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime138.2
    · exact primeQuadratic.2

lemma prime138_ne_primeQuadratic : prime138.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime138 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(227 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p227_dvd_exponent z : (ZMod 227)[X])) hs
  have he' : Q138.map (Int.castRingHom (ZMod 227)) = Qquad.map (Int.castRingHom (ZMod 227)) := by
    simpa [prime138, primeQuadratic] using he
  rw [Q138_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime138 : prime138.1.absNorm = 227 := by
  letI : prime138.1.LiesOver (Ideal.span {(227 : ℤ)}) := prime138.2.2
  have h := Ideal.pow_inertiaDeg (227 : ℕ) prime138.1
  rw [prime138_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 227 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(227 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (227 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p227_isMaximal : (Ideal.span {(227 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (227 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (227 : ℤ))).isMaximal (by simp)

theorem scalar_p227_factorization :
    Ideal.span {(227 : 𝓞 K28Cubic.K)} = prime138.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(227 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p227_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime138_ramification, primeQuadratic_ramification, prime138_ne_primeQuadratic] using hmap

noncomputable def v138 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime138.1
  isPrime := prime138.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime138.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre227 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v138]
def rawOriginalColumn227 : Fin 1 → Nat := ![51]
def rawTag227 : Fin 1 → Nat := ![117]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p227_class_relation :
    v138.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime138.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime138.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p227_factorization]
  exact ⟨227, rfl⟩

#print axioms Elkies28.K28RawSegment227.rawRoot117_is_root
#print axioms Elkies28.K28RawSegment227.primesOver_p227_eq
#print axioms Elkies28.K28RawSegment227.absNorm_prime138
#print axioms Elkies28.K28RawSegment227.scalar_p227_factorization
#print axioms Elkies28.K28RawSegment227.scalar_p227_class_relation

end
end Elkies28.K28RawSegment227
