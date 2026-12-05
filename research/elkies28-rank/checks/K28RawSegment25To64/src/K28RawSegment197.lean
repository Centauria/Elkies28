import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment197

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 197) := ⟨by norm_num⟩

/-- Raw zero-based column 47 is `197 r164`; its translated root is 76. -/
def rawRoot164 : ZMod 197 := 164
def t76 : ℤ := 76

lemma rawRoot164_model_change :
    -((K28Cubic.c1 : ZMod 197) * rawRoot164 + (K28Cubic.k : ZMod 197)) = t76 := by decide
lemma hEval_t76 : hEval 197 t76 = 0 := by decide
lemma c1_p197_ne_zero : (K28Cubic.c1 : ZMod 197) ≠ 0 := by decide

theorem rawRoot164_is_root : rawEval 197 rawRoot164 = 0 :=
  rawRoot_is_root 197 rawRoot164 t76 rawRoot164_model_change hEval_t76 c1_p197_ne_zero

theorem not_p197_dvd_exponent : ¬ 197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q76 : ℤ[X] := X - C t76
def Qquad : ℤ[X] := X ^ 2 + C t76 * X + C 134

lemma Q76_map : Q76.map (Int.castRingHom (ZMod 197)) = X - C (t76 : ZMod 197) := by simp [Q76]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 197)) =
    X ^ 2 + C (t76 : ZMod 197) * X + C 134 := by simp [Qquad, C_ofNat]

def p197Factors : Multiset ((ZMod 197)[X]) :=
  (X - C (t76 : ZMod 197)) ::ₘ (X ^ 2 + C (t76 : ZMod 197) * X + C 134) ::ₘ 0

lemma h_map_p197 :
    K28Cubic.h.map (Int.castRingHom (ZMod 197)) = p197Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 197)) =
    (X - C (t76 : ZMod 197)) * ((X ^ 2 + C (t76 : ZMod 197) * X + C 134) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 197) K28Cubic.cubA = 71 by decide,
    show Int.castRingHom (ZMod 197) K28Cubic.cubC = 60 by decide]
  have hlin : (134 : ZMod 197) - 76 ^ 2 = 71 := by decide
  have hconst : -(76 : ZMod 197) * 134 = 60 := by decide
  have hlinC : (C (134 : ZMod 197) : (ZMod 197)[X]) - C (76 : ZMod 197) ^ 2 = C 71 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 197 → (ZMod 197)[X]) hlin
  have hconstC : -(C (76 : ZMod 197) : (ZMod 197)[X]) * C 134 = C 60 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 197 → (ZMod 197)[X]) hconst
  norm_num [t76]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t76 : ZMod 197) * X + C 134).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t76 : ZMod 197) * X + C 134).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 197,
    ¬ (X ^ 2 + C (t76 : ZMod 197) * X + C 134).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t76 : ZMod 197) * X + C 134) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p197 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 197))) = p197Factors := by
  have hi : ∀ q ∈ p197Factors, Irreducible q := by
    intro q hq
    simp only [p197Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p197, normalizedFactors_prod_eq p197Factors hi]
  simp only [p197Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t76 : ZMod 197)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q76_mem : Q76.map (Int.castRingHom (ZMod 197)) ∈
    RingOfIntegers.monicFactorsMod theta 197 := by
  change Q76.map (Int.castRingHom (ZMod 197)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 197)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p197]
  simp [p197Factors, Q76_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 197)) ∈
    RingOfIntegers.monicFactorsMod theta 197 := by
  change Qquad.map (Int.castRingHom (ZMod 197)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 197)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p197]
  simp [p197Factors, Qquad_map]

noncomputable def prime76 : (Ideal.span {(197 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p197_dvd_exponent).symm ⟨Q76.map _, Q76_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(197 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p197_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime76_eq_span : prime76.1 = Ideal.span {(197 : 𝓞 K28Cubic.K), aeval theta Q76} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p197_dvd_exponent Q76_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(197 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p197_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t76 : ZMod 197)) ≠
    (X ^ 2 + C (t76 : ZMod 197) * X + C 134) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t76 : ZMod 197) : (ZMod 197)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime76_ramification : prime76.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime76]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p197_dvd_exponent Q76_mem, minpoly_theta, Q76_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p197, (monic_X_sub_C (t76 : ZMod 197)).normalize_eq_self]
  simp only [p197Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p197_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p197, quadratic_monic.normalize_eq_self]
  simp only [p197Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime76_inertia : prime76.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime76]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p197_dvd_exponent Q76_mem, Q76_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p197_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p197_eq :
    (Ideal.span {(197 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime76.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(197 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p197_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p197_dvd_exponent P' : (ZMod 197)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 197)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p197] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p197_dvd_exponent P' : (ZMod 197)[X]) = X - C (t76 : ZMod 197) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p197_dvd_exponent P' : (ZMod 197)[X]) =
            X ^ 2 + C (t76 : ZMod 197) * X + C 134 := by
      simpa [p197Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime76 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p197_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime76, Q76_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p197_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime76.2
    · exact primeQuadratic.2

lemma prime76_ne_primeQuadratic : prime76.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime76 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(197 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p197_dvd_exponent z : (ZMod 197)[X])) hs
  have he' : Q76.map (Int.castRingHom (ZMod 197)) = Qquad.map (Int.castRingHom (ZMod 197)) := by
    simpa [prime76, primeQuadratic] using he
  rw [Q76_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime76 : prime76.1.absNorm = 197 := by
  letI : prime76.1.LiesOver (Ideal.span {(197 : ℤ)}) := prime76.2.2
  have h := Ideal.pow_inertiaDeg (197 : ℕ) prime76.1
  rw [prime76_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 197 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(197 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (197 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p197_isMaximal : (Ideal.span {(197 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (197 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (197 : ℤ))).isMaximal (by simp)

theorem scalar_p197_factorization :
    Ideal.span {(197 : 𝓞 K28Cubic.K)} = prime76.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(197 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p197_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime76_ramification, primeQuadratic_ramification, prime76_ne_primeQuadratic] using hmap

noncomputable def v76 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime76.1
  isPrime := prime76.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime76.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre197 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v76]
def rawOriginalColumn197 : Fin 1 → Nat := ![47]
def rawTag197 : Fin 1 → Nat := ![164]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p197_class_relation :
    v76.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime76.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime76.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p197_factorization]
  exact ⟨197, rfl⟩

#print axioms Elkies28.K28RawSegment197.rawRoot164_is_root
#print axioms Elkies28.K28RawSegment197.primesOver_p197_eq
#print axioms Elkies28.K28RawSegment197.absNorm_prime76
#print axioms Elkies28.K28RawSegment197.scalar_p197_factorization
#print axioms Elkies28.K28RawSegment197.scalar_p197_class_relation

end
end Elkies28.K28RawSegment197
