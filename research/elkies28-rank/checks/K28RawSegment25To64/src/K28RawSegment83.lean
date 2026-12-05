import K28RawSegmentCommon

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment83

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 83) := ⟨by norm_num⟩

/-- Raw zero-based column 27 is `83 r16`; its translated root is 43. -/
def rawRoot16 : ZMod 83 := 16
def t43 : ℤ := 43

lemma rawRoot16_model_change :
    -((K28Cubic.c1 : ZMod 83) * rawRoot16 + (K28Cubic.k : ZMod 83)) = t43 := by decide
lemma hEval_t43 : hEval 83 t43 = 0 := by decide
lemma c1_eightyThree_ne_zero : (K28Cubic.c1 : ZMod 83) ≠ 0 := by decide

theorem rawRoot16_is_root : rawEval 83 rawRoot16 = 0 :=
  rawRoot_is_root 83 rawRoot16 t43 rawRoot16_model_change hEval_t43 c1_eightyThree_ne_zero

theorem not_eightyThree_dvd_exponent : ¬ 83 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 83 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q43 : ℤ[X] := X - C t43
def Qquad : ℤ[X] := X ^ 2 + C t43 * X + C 11

lemma Q43_map : Q43.map (Int.castRingHom (ZMod 83)) = X - C (t43 : ZMod 83) := by simp [Q43]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 83)) =
    X ^ 2 + C (t43 : ZMod 83) * X + C 11 := by simp [Qquad, C_ofNat]

def eightyThreeFactors : Multiset ((ZMod 83)[X]) :=
  (X - C (t43 : ZMod 83)) ::ₘ (X ^ 2 + C (t43 : ZMod 83) * X + C 11) ::ₘ 0

lemma h_map_eightyThree :
    K28Cubic.h.map (Int.castRingHom (ZMod 83)) = eightyThreeFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 83)) =
    (X - C (t43 : ZMod 83)) * ((X ^ 2 + C (t43 : ZMod 83) * X + C 11) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 83) K28Cubic.cubA = 71 by decide,
    show Int.castRingHom (ZMod 83) K28Cubic.cubC = 25 by decide]
  have hlin : (11 : ZMod 83) - 43 ^ 2 = 71 := by decide
  have hconst : -(43 : ZMod 83) * 11 = 25 := by decide
  have hlinC : (C (11 : ZMod 83) : (ZMod 83)[X]) - C (43 : ZMod 83) ^ 2 = C 71 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 83 → (ZMod 83)[X]) hlin
  have hconstC : -(C (43 : ZMod 83) : (ZMod 83)[X]) * C 11 = C 25 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 83 → (ZMod 83)[X]) hconst
  norm_num [t43]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t43 : ZMod 83) * X + C 11).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t43 : ZMod 83) * X + C 11).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 83,
    ¬ (X ^ 2 + C (t43 : ZMod 83) * X + C 11).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t43 : ZMod 83) * X + C 11) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_eightyThree :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 83))) = eightyThreeFactors := by
  have hi : ∀ q ∈ eightyThreeFactors, Irreducible q := by
    intro q hq
    simp only [eightyThreeFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_eightyThree, normalizedFactors_prod_eq eightyThreeFactors hi]
  simp only [eightyThreeFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t43 : ZMod 83)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q43_mem : Q43.map (Int.castRingHom (ZMod 83)) ∈
    RingOfIntegers.monicFactorsMod theta 83 := by
  change Q43.map (Int.castRingHom (ZMod 83)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 83)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_eightyThree]
  simp [eightyThreeFactors, Q43_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 83)) ∈
    RingOfIntegers.monicFactorsMod theta 83 := by
  change Qquad.map (Int.castRingHom (ZMod 83)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 83)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_eightyThree]
  simp [eightyThreeFactors, Qquad_map]

noncomputable def prime43 : (Ideal.span {(83 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_eightyThree_dvd_exponent).symm ⟨Q43.map _, Q43_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(83 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_eightyThree_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime43_eq_span : prime43.1 = Ideal.span {(83 : 𝓞 K28Cubic.K), aeval theta Q43} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_eightyThree_dvd_exponent Q43_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(83 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_eightyThree_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t43 : ZMod 83)) ≠
    (X ^ 2 + C (t43 : ZMod 83) * X + C 11) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t43 : ZMod 83) : (ZMod 83)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime43_ramification : prime43.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime43]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_eightyThree_dvd_exponent Q43_mem, minpoly_theta, Q43_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_eightyThree, (monic_X_sub_C (t43 : ZMod 83)).normalize_eq_self]
  simp only [eightyThreeFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_eightyThree_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_eightyThree, quadratic_monic.normalize_eq_self]
  simp only [eightyThreeFactors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime43_inertia : prime43.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime43]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_eightyThree_dvd_exponent Q43_mem, Q43_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_eightyThree_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_eightyThree_eq :
    (Ideal.span {(83 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime43.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(83 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_eightyThree_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_eightyThree_dvd_exponent P' : (ZMod 83)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 83)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_eightyThree] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_eightyThree_dvd_exponent P' : (ZMod 83)[X]) = X - C (t43 : ZMod 83) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_eightyThree_dvd_exponent P' : (ZMod 83)[X]) =
            X ^ 2 + C (t43 : ZMod 83) * X + C 11 := by
      simpa [eightyThreeFactors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime43 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_eightyThree_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime43, Q43_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_eightyThree_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime43.2
    · exact primeQuadratic.2

lemma prime43_ne_primeQuadratic : prime43.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime43 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(83 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_eightyThree_dvd_exponent z : (ZMod 83)[X])) hs
  have he' : Q43.map (Int.castRingHom (ZMod 83)) = Qquad.map (Int.castRingHom (ZMod 83)) := by
    simpa [prime43, primeQuadratic] using he
  rw [Q43_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime43 : prime43.1.absNorm = 83 := by
  letI : prime43.1.LiesOver (Ideal.span {(83 : ℤ)}) := prime43.2.2
  have h := Ideal.pow_inertiaDeg (83 : ℕ) prime43.1
  rw [prime43_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 83 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(83 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (83 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_eightyThree_isMaximal : (Ideal.span {(83 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (83 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (83 : ℤ))).isMaximal (by simp)

theorem scalar_eightyThree_factorization :
    Ideal.span {(83 : 𝓞 K28Cubic.K)} = prime43.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(83 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_eightyThree_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime43_ramification, primeQuadratic_ramification, prime43_ne_primeQuadratic] using hmap

noncomputable def v43 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime43.1
  isPrime := prime43.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime43.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre83 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v43]
def rawOriginalColumn83 : Fin 1 → Nat := ![27]
def rawTag83 : Fin 1 → Nat := ![16]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_eightyThree_class_relation :
    v43.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime43.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime43.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_eightyThree_factorization]
  exact ⟨83, rfl⟩

#print axioms Elkies28.K28RawSegment83.rawRoot16_is_root
#print axioms Elkies28.K28RawSegment83.primesOver_eightyThree_eq
#print axioms Elkies28.K28RawSegment83.absNorm_prime43
#print axioms Elkies28.K28RawSegment83.scalar_eightyThree_factorization
#print axioms Elkies28.K28RawSegment83.scalar_eightyThree_class_relation

end
end Elkies28.K28RawSegment83
