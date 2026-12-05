import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment139

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 139) := ⟨by norm_num⟩

/-- Raw zero-based column 41 is `139 r48`; its translated root is 126. -/
def rawRoot48 : ZMod 139 := 48
def t126 : ℤ := 126

lemma rawRoot48_model_change :
    -((K28Cubic.c1 : ZMod 139) * rawRoot48 + (K28Cubic.k : ZMod 139)) = t126 := by decide
lemma hEval_t126 : hEval 139 t126 = 0 := by decide
lemma c1_p139_ne_zero : (K28Cubic.c1 : ZMod 139) ≠ 0 := by decide

theorem rawRoot48_is_root : rawEval 139 rawRoot48 = 0 :=
  rawRoot_is_root 139 rawRoot48 t126 rawRoot48_model_change hEval_t126 c1_p139_ne_zero

theorem not_p139_dvd_exponent : ¬ 139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q126 : ℤ[X] := X - C t126
def Qquad : ℤ[X] := X ^ 2 + C t126 * X + C 78

lemma Q126_map : Q126.map (Int.castRingHom (ZMod 139)) = X - C (t126 : ZMod 139) := by simp [Q126]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 139)) =
    X ^ 2 + C (t126 : ZMod 139) * X + C 78 := by simp [Qquad, C_ofNat]

def p139Factors : Multiset ((ZMod 139)[X]) :=
  (X - C (t126 : ZMod 139)) ::ₘ (X ^ 2 + C (t126 : ZMod 139) * X + C 78) ::ₘ 0

lemma h_map_p139 :
    K28Cubic.h.map (Int.castRingHom (ZMod 139)) = p139Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 139)) =
    (X - C (t126 : ZMod 139)) * ((X ^ 2 + C (t126 : ZMod 139) * X + C 78) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 139) K28Cubic.cubA = 48 by decide,
    show Int.castRingHom (ZMod 139) K28Cubic.cubC = 41 by decide]
  have hlin : (78 : ZMod 139) - 126 ^ 2 = 48 := by decide
  have hconst : -(126 : ZMod 139) * 78 = 41 := by decide
  have hlinC : (C (78 : ZMod 139) : (ZMod 139)[X]) - C (126 : ZMod 139) ^ 2 = C 48 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 139 → (ZMod 139)[X]) hlin
  have hconstC : -(C (126 : ZMod 139) : (ZMod 139)[X]) * C 78 = C 41 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 139 → (ZMod 139)[X]) hconst
  norm_num [t126]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t126 : ZMod 139) * X + C 78).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t126 : ZMod 139) * X + C 78).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 139,
    ¬ (X ^ 2 + C (t126 : ZMod 139) * X + C 78).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t126 : ZMod 139) * X + C 78) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p139 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 139))) = p139Factors := by
  have hi : ∀ q ∈ p139Factors, Irreducible q := by
    intro q hq
    simp only [p139Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p139, normalizedFactors_prod_eq p139Factors hi]
  simp only [p139Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t126 : ZMod 139)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q126_mem : Q126.map (Int.castRingHom (ZMod 139)) ∈
    RingOfIntegers.monicFactorsMod theta 139 := by
  change Q126.map (Int.castRingHom (ZMod 139)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 139)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p139]
  simp [p139Factors, Q126_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 139)) ∈
    RingOfIntegers.monicFactorsMod theta 139 := by
  change Qquad.map (Int.castRingHom (ZMod 139)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 139)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p139]
  simp [p139Factors, Qquad_map]

noncomputable def prime126 : (Ideal.span {(139 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p139_dvd_exponent).symm ⟨Q126.map _, Q126_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(139 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p139_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime126_eq_span : prime126.1 = Ideal.span {(139 : 𝓞 K28Cubic.K), aeval theta Q126} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p139_dvd_exponent Q126_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(139 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p139_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t126 : ZMod 139)) ≠
    (X ^ 2 + C (t126 : ZMod 139) * X + C 78) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t126 : ZMod 139) : (ZMod 139)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime126_ramification : prime126.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime126]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p139_dvd_exponent Q126_mem, minpoly_theta, Q126_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p139, (monic_X_sub_C (t126 : ZMod 139)).normalize_eq_self]
  simp only [p139Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p139_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p139, quadratic_monic.normalize_eq_self]
  simp only [p139Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime126_inertia : prime126.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime126]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p139_dvd_exponent Q126_mem, Q126_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p139_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p139_eq :
    (Ideal.span {(139 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime126.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(139 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p139_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p139_dvd_exponent P' : (ZMod 139)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 139)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p139] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p139_dvd_exponent P' : (ZMod 139)[X]) = X - C (t126 : ZMod 139) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p139_dvd_exponent P' : (ZMod 139)[X]) =
            X ^ 2 + C (t126 : ZMod 139) * X + C 78 := by
      simpa [p139Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime126 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p139_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime126, Q126_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p139_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime126.2
    · exact primeQuadratic.2

lemma prime126_ne_primeQuadratic : prime126.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime126 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(139 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p139_dvd_exponent z : (ZMod 139)[X])) hs
  have he' : Q126.map (Int.castRingHom (ZMod 139)) = Qquad.map (Int.castRingHom (ZMod 139)) := by
    simpa [prime126, primeQuadratic] using he
  rw [Q126_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime126 : prime126.1.absNorm = 139 := by
  letI : prime126.1.LiesOver (Ideal.span {(139 : ℤ)}) := prime126.2.2
  have h := Ideal.pow_inertiaDeg (139 : ℕ) prime126.1
  rw [prime126_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 139 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(139 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (139 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p139_isMaximal : (Ideal.span {(139 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (139 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (139 : ℤ))).isMaximal (by simp)

theorem scalar_p139_factorization :
    Ideal.span {(139 : 𝓞 K28Cubic.K)} = prime126.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(139 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p139_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime126_ramification, primeQuadratic_ramification, prime126_ne_primeQuadratic] using hmap

noncomputable def v126 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime126.1
  isPrime := prime126.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime126.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre139 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v126]
def rawOriginalColumn139 : Fin 1 → Nat := ![41]
def rawTag139 : Fin 1 → Nat := ![48]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p139_class_relation :
    v126.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime126.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime126.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p139_factorization]
  exact ⟨139, rfl⟩

#print axioms Elkies28.K28RawSegment139.rawRoot48_is_root
#print axioms Elkies28.K28RawSegment139.primesOver_p139_eq
#print axioms Elkies28.K28RawSegment139.absNorm_prime126
#print axioms Elkies28.K28RawSegment139.scalar_p139_factorization
#print axioms Elkies28.K28RawSegment139.scalar_p139_class_relation

end
end Elkies28.K28RawSegment139
