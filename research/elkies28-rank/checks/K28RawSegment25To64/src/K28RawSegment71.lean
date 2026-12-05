import K28RawSegmentCommon

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment71

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩

/-- Raw zero-based column 26 is `71 r62`; its translated root is 20. -/
def rawRoot62 : ZMod 71 := 62
def t20 : ℤ := 20

lemma rawRoot62_model_change :
    -((K28Cubic.c1 : ZMod 71) * rawRoot62 + (K28Cubic.k : ZMod 71)) = t20 := by decide
lemma hEval_t20 : hEval 71 t20 = 0 := by decide
lemma c1_seventyOne_ne_zero : (K28Cubic.c1 : ZMod 71) ≠ 0 := by decide

theorem rawRoot62_is_root : rawEval 71 rawRoot62 = 0 :=
  rawRoot_is_root 71 rawRoot62 t20 rawRoot62_model_change hEval_t20 c1_seventyOne_ne_zero

theorem not_seventyOne_dvd_exponent : ¬ 71 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 71 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q20 : ℤ[X] := X - C t20
def Qquad : ℤ[X] := X ^ 2 + C t20 * X + C 58

lemma Q20_map : Q20.map (Int.castRingHom (ZMod 71)) = X - C (t20 : ZMod 71) := by simp [Q20]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 71)) =
    X ^ 2 + C (t20 : ZMod 71) * X + C 58 := by simp [Qquad, C_ofNat]

def seventyOneFactors : Multiset ((ZMod 71)[X]) :=
  (X - C (t20 : ZMod 71)) ::ₘ (X ^ 2 + C (t20 : ZMod 71) * X + C 58) ::ₘ 0

lemma h_map_seventyOne :
    K28Cubic.h.map (Int.castRingHom (ZMod 71)) = seventyOneFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 71)) =
    (X - C (t20 : ZMod 71)) * ((X ^ 2 + C (t20 : ZMod 71) * X + C 58) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 71) K28Cubic.cubA = 13 by decide,
    show Int.castRingHom (ZMod 71) K28Cubic.cubC = 47 by decide]
  have hlin : (58 : ZMod 71) - 20 ^ 2 = 13 := by decide
  have hconst : -(20 : ZMod 71) * 58 = 47 := by decide
  have hlinC : (C (58 : ZMod 71) : (ZMod 71)[X]) - C (20 : ZMod 71) ^ 2 = C 13 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 71 → (ZMod 71)[X]) hlin
  have hconstC : -(C (20 : ZMod 71) : (ZMod 71)[X]) * C 58 = C 47 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 71 → (ZMod 71)[X]) hconst
  norm_num [t20]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t20 : ZMod 71) * X + C 58).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t20 : ZMod 71) * X + C 58).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 71,
    ¬ (X ^ 2 + C (t20 : ZMod 71) * X + C 58).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t20 : ZMod 71) * X + C 58) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_seventyOne :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 71))) = seventyOneFactors := by
  have hi : ∀ q ∈ seventyOneFactors, Irreducible q := by
    intro q hq
    simp only [seventyOneFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_seventyOne, normalizedFactors_prod_eq seventyOneFactors hi]
  simp only [seventyOneFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t20 : ZMod 71)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q20_mem : Q20.map (Int.castRingHom (ZMod 71)) ∈
    RingOfIntegers.monicFactorsMod theta 71 := by
  change Q20.map (Int.castRingHom (ZMod 71)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 71)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_seventyOne]
  simp [seventyOneFactors, Q20_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 71)) ∈
    RingOfIntegers.monicFactorsMod theta 71 := by
  change Qquad.map (Int.castRingHom (ZMod 71)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 71)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_seventyOne]
  simp [seventyOneFactors, Qquad_map]

noncomputable def prime20 : (Ideal.span {(71 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventyOne_dvd_exponent).symm ⟨Q20.map _, Q20_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(71 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventyOne_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime20_eq_span : prime20.1 = Ideal.span {(71 : 𝓞 K28Cubic.K), aeval theta Q20} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_seventyOne_dvd_exponent Q20_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(71 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_seventyOne_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t20 : ZMod 71)) ≠
    (X ^ 2 + C (t20 : ZMod 71) * X + C 58) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t20 : ZMod 71) : (ZMod 71)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime20_ramification : prime20.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime20]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventyOne_dvd_exponent Q20_mem, minpoly_theta, Q20_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_seventyOne, (monic_X_sub_C (t20 : ZMod 71)).normalize_eq_self]
  simp only [seventyOneFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventyOne_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_seventyOne, quadratic_monic.normalize_eq_self]
  simp only [seventyOneFactors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime20_inertia : prime20.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime20]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventyOne_dvd_exponent Q20_mem, Q20_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventyOne_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_seventyOne_eq :
    (Ideal.span {(71 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime20.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(71 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_seventyOne_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_seventyOne_dvd_exponent P' : (ZMod 71)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 71)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_seventyOne] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_seventyOne_dvd_exponent P' : (ZMod 71)[X]) = X - C (t20 : ZMod 71) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_seventyOne_dvd_exponent P' : (ZMod 71)[X]) =
            X ^ 2 + C (t20 : ZMod 71) * X + C 58 := by
      simpa [seventyOneFactors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime20 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_seventyOne_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime20, Q20_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_seventyOne_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime20.2
    · exact primeQuadratic.2

lemma prime20_ne_primeQuadratic : prime20.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime20 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(71 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_seventyOne_dvd_exponent z : (ZMod 71)[X])) hs
  have he' : Q20.map (Int.castRingHom (ZMod 71)) = Qquad.map (Int.castRingHom (ZMod 71)) := by
    simpa [prime20, primeQuadratic] using he
  rw [Q20_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime20 : prime20.1.absNorm = 71 := by
  letI : prime20.1.LiesOver (Ideal.span {(71 : ℤ)}) := prime20.2.2
  have h := Ideal.pow_inertiaDeg (71 : ℕ) prime20.1
  rw [prime20_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 71 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(71 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (71 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_seventyOne_isMaximal : (Ideal.span {(71 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (71 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (71 : ℤ))).isMaximal (by simp)

theorem scalar_seventyOne_factorization :
    Ideal.span {(71 : 𝓞 K28Cubic.K)} = prime20.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(71 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_seventyOne_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime20_ramification, primeQuadratic_ramification, prime20_ne_primeQuadratic] using hmap

noncomputable def v20 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime20.1
  isPrime := prime20.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime20.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre71 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v20]
def rawOriginalColumn71 : Fin 1 → Nat := ![26]
def rawTag71 : Fin 1 → Nat := ![62]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_seventyOne_class_relation :
    v20.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime20.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime20.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_seventyOne_factorization]
  exact ⟨71, rfl⟩

#print axioms Elkies28.K28RawSegment71.rawRoot62_is_root
#print axioms Elkies28.K28RawSegment71.primesOver_seventyOne_eq
#print axioms Elkies28.K28RawSegment71.absNorm_prime20
#print axioms Elkies28.K28RawSegment71.scalar_seventyOne_factorization
#print axioms Elkies28.K28RawSegment71.scalar_seventyOne_class_relation

end
end Elkies28.K28RawSegment71
