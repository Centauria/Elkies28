import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment163

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 163) := ⟨by norm_num⟩

/-- Raw zero-based column 43 is `163 r128`; its translated root is 123. -/
def rawRoot128 : ZMod 163 := 128
def t123 : ℤ := 123

lemma rawRoot128_model_change :
    -((K28Cubic.c1 : ZMod 163) * rawRoot128 + (K28Cubic.k : ZMod 163)) = t123 := by decide
lemma hEval_t123 : hEval 163 t123 = 0 := by decide
lemma c1_p163_ne_zero : (K28Cubic.c1 : ZMod 163) ≠ 0 := by decide

theorem rawRoot128_is_root : rawEval 163 rawRoot128 = 0 :=
  rawRoot_is_root 163 rawRoot128 t123 rawRoot128_model_change hEval_t123 c1_p163_ne_zero

theorem not_p163_dvd_exponent : ¬ 163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q123 : ℤ[X] := X - C t123
def Qquad : ℤ[X] := X ^ 2 + C t123 * X + C 47

lemma Q123_map : Q123.map (Int.castRingHom (ZMod 163)) = X - C (t123 : ZMod 163) := by simp [Q123]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 163)) =
    X ^ 2 + C (t123 : ZMod 163) * X + C 47 := by simp [Qquad, C_ofNat]

def p163Factors : Multiset ((ZMod 163)[X]) :=
  (X - C (t123 : ZMod 163)) ::ₘ (X ^ 2 + C (t123 : ZMod 163) * X + C 47) ::ₘ 0

lemma h_map_p163 :
    K28Cubic.h.map (Int.castRingHom (ZMod 163)) = p163Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 163)) =
    (X - C (t123 : ZMod 163)) * ((X ^ 2 + C (t123 : ZMod 163) * X + C 47) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 163) K28Cubic.cubA = 77 by decide,
    show Int.castRingHom (ZMod 163) K28Cubic.cubC = 87 by decide]
  have hlin : (47 : ZMod 163) - 123 ^ 2 = 77 := by decide
  have hconst : -(123 : ZMod 163) * 47 = 87 := by decide
  have hlinC : (C (47 : ZMod 163) : (ZMod 163)[X]) - C (123 : ZMod 163) ^ 2 = C 77 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 163 → (ZMod 163)[X]) hlin
  have hconstC : -(C (123 : ZMod 163) : (ZMod 163)[X]) * C 47 = C 87 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 163 → (ZMod 163)[X]) hconst
  norm_num [t123]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t123 : ZMod 163) * X + C 47).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t123 : ZMod 163) * X + C 47).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 163,
    ¬ (X ^ 2 + C (t123 : ZMod 163) * X + C 47).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t123 : ZMod 163) * X + C 47) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p163 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 163))) = p163Factors := by
  have hi : ∀ q ∈ p163Factors, Irreducible q := by
    intro q hq
    simp only [p163Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p163, normalizedFactors_prod_eq p163Factors hi]
  simp only [p163Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t123 : ZMod 163)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q123_mem : Q123.map (Int.castRingHom (ZMod 163)) ∈
    RingOfIntegers.monicFactorsMod theta 163 := by
  change Q123.map (Int.castRingHom (ZMod 163)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 163)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p163]
  simp [p163Factors, Q123_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 163)) ∈
    RingOfIntegers.monicFactorsMod theta 163 := by
  change Qquad.map (Int.castRingHom (ZMod 163)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 163)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p163]
  simp [p163Factors, Qquad_map]

noncomputable def prime123 : (Ideal.span {(163 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p163_dvd_exponent).symm ⟨Q123.map _, Q123_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(163 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p163_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime123_eq_span : prime123.1 = Ideal.span {(163 : 𝓞 K28Cubic.K), aeval theta Q123} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p163_dvd_exponent Q123_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(163 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p163_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t123 : ZMod 163)) ≠
    (X ^ 2 + C (t123 : ZMod 163) * X + C 47) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t123 : ZMod 163) : (ZMod 163)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime123_ramification : prime123.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime123]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p163_dvd_exponent Q123_mem, minpoly_theta, Q123_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p163, (monic_X_sub_C (t123 : ZMod 163)).normalize_eq_self]
  simp only [p163Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p163_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p163, quadratic_monic.normalize_eq_self]
  simp only [p163Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime123_inertia : prime123.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime123]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p163_dvd_exponent Q123_mem, Q123_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p163_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p163_eq :
    (Ideal.span {(163 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime123.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(163 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p163_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p163_dvd_exponent P' : (ZMod 163)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 163)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p163] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p163_dvd_exponent P' : (ZMod 163)[X]) = X - C (t123 : ZMod 163) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p163_dvd_exponent P' : (ZMod 163)[X]) =
            X ^ 2 + C (t123 : ZMod 163) * X + C 47 := by
      simpa [p163Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime123 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p163_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime123, Q123_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p163_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime123.2
    · exact primeQuadratic.2

lemma prime123_ne_primeQuadratic : prime123.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime123 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(163 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p163_dvd_exponent z : (ZMod 163)[X])) hs
  have he' : Q123.map (Int.castRingHom (ZMod 163)) = Qquad.map (Int.castRingHom (ZMod 163)) := by
    simpa [prime123, primeQuadratic] using he
  rw [Q123_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime123 : prime123.1.absNorm = 163 := by
  letI : prime123.1.LiesOver (Ideal.span {(163 : ℤ)}) := prime123.2.2
  have h := Ideal.pow_inertiaDeg (163 : ℕ) prime123.1
  rw [prime123_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 163 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(163 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (163 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p163_isMaximal : (Ideal.span {(163 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (163 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (163 : ℤ))).isMaximal (by simp)

theorem scalar_p163_factorization :
    Ideal.span {(163 : 𝓞 K28Cubic.K)} = prime123.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(163 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p163_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime123_ramification, primeQuadratic_ramification, prime123_ne_primeQuadratic] using hmap

noncomputable def v123 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime123.1
  isPrime := prime123.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime123.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre163 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v123]
def rawOriginalColumn163 : Fin 1 → Nat := ![43]
def rawTag163 : Fin 1 → Nat := ![128]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p163_class_relation :
    v123.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime123.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime123.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p163_factorization]
  exact ⟨163, rfl⟩

#print axioms Elkies28.K28RawSegment163.rawRoot128_is_root
#print axioms Elkies28.K28RawSegment163.primesOver_p163_eq
#print axioms Elkies28.K28RawSegment163.absNorm_prime123
#print axioms Elkies28.K28RawSegment163.scalar_p163_factorization
#print axioms Elkies28.K28RawSegment163.scalar_p163_class_relation

end
end Elkies28.K28RawSegment163
