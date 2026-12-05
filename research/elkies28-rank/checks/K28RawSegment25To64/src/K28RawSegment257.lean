import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment257

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩

/-- Raw zero-based column 57 is `257 r205`; its translated root is 215. -/
def rawRoot205 : ZMod 257 := 205
def t215 : ℤ := 215

lemma rawRoot205_model_change :
    -((K28Cubic.c1 : ZMod 257) * rawRoot205 + (K28Cubic.k : ZMod 257)) = t215 := by decide
lemma hEval_t215 : hEval 257 t215 = 0 := by decide
lemma c1_p257_ne_zero : (K28Cubic.c1 : ZMod 257) ≠ 0 := by decide

theorem rawRoot205_is_root : rawEval 257 rawRoot205 = 0 :=
  rawRoot_is_root 257 rawRoot205 t215 rawRoot205_model_change hEval_t215 c1_p257_ne_zero

theorem not_p257_dvd_exponent : ¬ 257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q215 : ℤ[X] := X - C t215
def Qquad : ℤ[X] := X ^ 2 + C t215 * X + C 24

lemma Q215_map : Q215.map (Int.castRingHom (ZMod 257)) = X - C (t215 : ZMod 257) := by simp [Q215]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 257)) =
    X ^ 2 + C (t215 : ZMod 257) * X + C 24 := by simp [Qquad, C_ofNat]

def p257Factors : Multiset ((ZMod 257)[X]) :=
  (X - C (t215 : ZMod 257)) ::ₘ (X ^ 2 + C (t215 : ZMod 257) * X + C 24) ::ₘ 0

lemma h_map_p257 :
    K28Cubic.h.map (Int.castRingHom (ZMod 257)) = p257Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 257)) =
    (X - C (t215 : ZMod 257)) * ((X ^ 2 + C (t215 : ZMod 257) * X + C 24) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 257) K28Cubic.cubA = 59 by decide,
    show Int.castRingHom (ZMod 257) K28Cubic.cubC = 237 by decide]
  have hlin : (24 : ZMod 257) - 215 ^ 2 = 59 := by decide
  have hconst : -(215 : ZMod 257) * 24 = 237 := by decide
  have hlinC : (C (24 : ZMod 257) : (ZMod 257)[X]) - C (215 : ZMod 257) ^ 2 = C 59 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 257 → (ZMod 257)[X]) hlin
  have hconstC : -(C (215 : ZMod 257) : (ZMod 257)[X]) * C 24 = C 237 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 257 → (ZMod 257)[X]) hconst
  norm_num [t215]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t215 : ZMod 257) * X + C 24).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t215 : ZMod 257) * X + C 24).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 257,
    ¬ (X ^ 2 + C (t215 : ZMod 257) * X + C 24).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t215 : ZMod 257) * X + C 24) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p257 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 257))) = p257Factors := by
  have hi : ∀ q ∈ p257Factors, Irreducible q := by
    intro q hq
    simp only [p257Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p257, normalizedFactors_prod_eq p257Factors hi]
  simp only [p257Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t215 : ZMod 257)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q215_mem : Q215.map (Int.castRingHom (ZMod 257)) ∈
    RingOfIntegers.monicFactorsMod theta 257 := by
  change Q215.map (Int.castRingHom (ZMod 257)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 257)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p257]
  simp [p257Factors, Q215_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 257)) ∈
    RingOfIntegers.monicFactorsMod theta 257 := by
  change Qquad.map (Int.castRingHom (ZMod 257)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 257)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p257]
  simp [p257Factors, Qquad_map]

noncomputable def prime215 : (Ideal.span {(257 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p257_dvd_exponent).symm ⟨Q215.map _, Q215_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(257 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p257_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime215_eq_span : prime215.1 = Ideal.span {(257 : 𝓞 K28Cubic.K), aeval theta Q215} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p257_dvd_exponent Q215_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(257 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p257_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t215 : ZMod 257)) ≠
    (X ^ 2 + C (t215 : ZMod 257) * X + C 24) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t215 : ZMod 257) : (ZMod 257)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime215_ramification : prime215.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime215]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p257_dvd_exponent Q215_mem, minpoly_theta, Q215_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p257, (monic_X_sub_C (t215 : ZMod 257)).normalize_eq_self]
  simp only [p257Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p257_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p257, quadratic_monic.normalize_eq_self]
  simp only [p257Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime215_inertia : prime215.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime215]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p257_dvd_exponent Q215_mem, Q215_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p257_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p257_eq :
    (Ideal.span {(257 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime215.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(257 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p257_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p257_dvd_exponent P' : (ZMod 257)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 257)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p257] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p257_dvd_exponent P' : (ZMod 257)[X]) = X - C (t215 : ZMod 257) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p257_dvd_exponent P' : (ZMod 257)[X]) =
            X ^ 2 + C (t215 : ZMod 257) * X + C 24 := by
      simpa [p257Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime215 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p257_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime215, Q215_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p257_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime215.2
    · exact primeQuadratic.2

lemma prime215_ne_primeQuadratic : prime215.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime215 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(257 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p257_dvd_exponent z : (ZMod 257)[X])) hs
  have he' : Q215.map (Int.castRingHom (ZMod 257)) = Qquad.map (Int.castRingHom (ZMod 257)) := by
    simpa [prime215, primeQuadratic] using he
  rw [Q215_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime215 : prime215.1.absNorm = 257 := by
  letI : prime215.1.LiesOver (Ideal.span {(257 : ℤ)}) := prime215.2.2
  have h := Ideal.pow_inertiaDeg (257 : ℕ) prime215.1
  rw [prime215_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 257 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(257 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (257 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p257_isMaximal : (Ideal.span {(257 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (257 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (257 : ℤ))).isMaximal (by simp)

theorem scalar_p257_factorization :
    Ideal.span {(257 : 𝓞 K28Cubic.K)} = prime215.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(257 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p257_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime215_ramification, primeQuadratic_ramification, prime215_ne_primeQuadratic] using hmap

noncomputable def v215 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime215.1
  isPrime := prime215.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime215.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre257 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v215]
def rawOriginalColumn257 : Fin 1 → Nat := ![57]
def rawTag257 : Fin 1 → Nat := ![205]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p257_class_relation :
    v215.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime215.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime215.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p257_factorization]
  exact ⟨257, rfl⟩

#print axioms Elkies28.K28RawSegment257.rawRoot205_is_root
#print axioms Elkies28.K28RawSegment257.primesOver_p257_eq
#print axioms Elkies28.K28RawSegment257.absNorm_prime215
#print axioms Elkies28.K28RawSegment257.scalar_p257_factorization
#print axioms Elkies28.K28RawSegment257.scalar_p257_class_relation

end
end Elkies28.K28RawSegment257
