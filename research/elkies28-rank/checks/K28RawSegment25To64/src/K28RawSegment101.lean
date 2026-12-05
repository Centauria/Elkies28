import K28RawSegmentCommon

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment101

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-- Raw zero-based column 29 is `101 r56`; its translated root is 72. -/
def rawRoot56 : ZMod 101 := 56
def t72 : ℤ := 72

lemma rawRoot56_model_change :
    -((K28Cubic.c1 : ZMod 101) * rawRoot56 + (K28Cubic.k : ZMod 101)) = t72 := by decide
lemma hEval_t72 : hEval 101 t72 = 0 := by decide
lemma c1_oneHundredOne_ne_zero : (K28Cubic.c1 : ZMod 101) ≠ 0 := by decide

theorem rawRoot56_is_root : rawEval 101 rawRoot56 = 0 :=
  rawRoot_is_root 101 rawRoot56 t72 rawRoot56_model_change hEval_t72 c1_oneHundredOne_ne_zero

theorem not_oneHundredOne_dvd_exponent : ¬ 101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q72 : ℤ[X] := X - C t72
def Qquad : ℤ[X] := X ^ 2 + C t72 * X + C 22

lemma Q72_map : Q72.map (Int.castRingHom (ZMod 101)) = X - C (t72 : ZMod 101) := by simp [Q72]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 101)) =
    X ^ 2 + C (t72 : ZMod 101) * X + C 22 := by simp [Qquad, C_ofNat]

def oneHundredOneFactors : Multiset ((ZMod 101)[X]) :=
  (X - C (t72 : ZMod 101)) ::ₘ (X ^ 2 + C (t72 : ZMod 101) * X + C 22) ::ₘ 0

lemma h_map_oneHundredOne :
    K28Cubic.h.map (Int.castRingHom (ZMod 101)) = oneHundredOneFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 101)) =
    (X - C (t72 : ZMod 101)) * ((X ^ 2 + C (t72 : ZMod 101) * X + C 22) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 101) K28Cubic.cubA = 90 by decide,
    show Int.castRingHom (ZMod 101) K28Cubic.cubC = 32 by decide]
  have hlin : (22 : ZMod 101) - 72 ^ 2 = 90 := by decide
  have hconst : -(72 : ZMod 101) * 22 = 32 := by decide
  have hlinC : (C (22 : ZMod 101) : (ZMod 101)[X]) - C (72 : ZMod 101) ^ 2 = C 90 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 101 → (ZMod 101)[X]) hlin
  have hconstC : -(C (72 : ZMod 101) : (ZMod 101)[X]) * C 22 = C 32 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 101 → (ZMod 101)[X]) hconst
  norm_num [t72]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t72 : ZMod 101) * X + C 22).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t72 : ZMod 101) * X + C 22).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 101,
    ¬ (X ^ 2 + C (t72 : ZMod 101) * X + C 22).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t72 : ZMod 101) * X + C 22) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_oneHundredOne :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 101))) = oneHundredOneFactors := by
  have hi : ∀ q ∈ oneHundredOneFactors, Irreducible q := by
    intro q hq
    simp only [oneHundredOneFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_oneHundredOne, normalizedFactors_prod_eq oneHundredOneFactors hi]
  simp only [oneHundredOneFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t72 : ZMod 101)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q72_mem : Q72.map (Int.castRingHom (ZMod 101)) ∈
    RingOfIntegers.monicFactorsMod theta 101 := by
  change Q72.map (Int.castRingHom (ZMod 101)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 101)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredOne]
  simp [oneHundredOneFactors, Q72_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 101)) ∈
    RingOfIntegers.monicFactorsMod theta 101 := by
  change Qquad.map (Int.castRingHom (ZMod 101)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 101)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredOne]
  simp [oneHundredOneFactors, Qquad_map]

noncomputable def prime72 : (Ideal.span {(101 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredOne_dvd_exponent).symm ⟨Q72.map _, Q72_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(101 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredOne_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime72_eq_span : prime72.1 = Ideal.span {(101 : 𝓞 K28Cubic.K), aeval theta Q72} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredOne_dvd_exponent Q72_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(101 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredOne_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t72 : ZMod 101)) ≠
    (X ^ 2 + C (t72 : ZMod 101) * X + C 22) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t72 : ZMod 101) : (ZMod 101)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime72_ramification : prime72.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime72]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredOne_dvd_exponent Q72_mem, minpoly_theta, Q72_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_oneHundredOne, (monic_X_sub_C (t72 : ZMod 101)).normalize_eq_self]
  simp only [oneHundredOneFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredOne_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_oneHundredOne, quadratic_monic.normalize_eq_self]
  simp only [oneHundredOneFactors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime72_inertia : prime72.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime72]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredOne_dvd_exponent Q72_mem, Q72_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredOne_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_oneHundredOne_eq :
    (Ideal.span {(101 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime72.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(101 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredOne_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredOne_dvd_exponent P' : (ZMod 101)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 101)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_oneHundredOne] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_oneHundredOne_dvd_exponent P' : (ZMod 101)[X]) = X - C (t72 : ZMod 101) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredOne_dvd_exponent P' : (ZMod 101)[X]) =
            X ^ 2 + C (t72 : ZMod 101) * X + C 22 := by
      simpa [oneHundredOneFactors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime72 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredOne_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime72, Q72_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredOne_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime72.2
    · exact primeQuadratic.2

lemma prime72_ne_primeQuadratic : prime72.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime72 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(101 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredOne_dvd_exponent z : (ZMod 101)[X])) hs
  have he' : Q72.map (Int.castRingHom (ZMod 101)) = Qquad.map (Int.castRingHom (ZMod 101)) := by
    simpa [prime72, primeQuadratic] using he
  rw [Q72_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime72 : prime72.1.absNorm = 101 := by
  letI : prime72.1.LiesOver (Ideal.span {(101 : ℤ)}) := prime72.2.2
  have h := Ideal.pow_inertiaDeg (101 : ℕ) prime72.1
  rw [prime72_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 101 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(101 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (101 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_oneHundredOne_isMaximal : (Ideal.span {(101 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (101 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (101 : ℤ))).isMaximal (by simp)

theorem scalar_oneHundredOne_factorization :
    Ideal.span {(101 : 𝓞 K28Cubic.K)} = prime72.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(101 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_oneHundredOne_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime72_ramification, primeQuadratic_ramification, prime72_ne_primeQuadratic] using hmap

noncomputable def v72 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime72.1
  isPrime := prime72.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime72.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre101 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v72]
def rawOriginalColumn101 : Fin 1 → Nat := ![29]
def rawTag101 : Fin 1 → Nat := ![56]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_oneHundredOne_class_relation :
    v72.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime72.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime72.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_oneHundredOne_factorization]
  exact ⟨101, rfl⟩

#print axioms Elkies28.K28RawSegment101.rawRoot56_is_root
#print axioms Elkies28.K28RawSegment101.primesOver_oneHundredOne_eq
#print axioms Elkies28.K28RawSegment101.absNorm_prime72
#print axioms Elkies28.K28RawSegment101.scalar_oneHundredOne_factorization
#print axioms Elkies28.K28RawSegment101.scalar_oneHundredOne_class_relation

end
end Elkies28.K28RawSegment101
