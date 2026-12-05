import K28RawSegmentCommon

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment67

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- Raw zero-based column 25 is `67 r51`; its translated root is 34. -/
def rawRoot51 : ZMod 67 := 51
def t34 : ℤ := 34

lemma rawRoot51_model_change :
    -((K28Cubic.c1 : ZMod 67) * rawRoot51 + (K28Cubic.k : ZMod 67)) = t34 := by decide
lemma hEval_t34 : hEval 67 t34 = 0 := by decide
lemma c1_sixtySeven_ne_zero : (K28Cubic.c1 : ZMod 67) ≠ 0 := by decide

theorem rawRoot51_is_root : rawEval 67 rawRoot51 = 0 :=
  rawRoot_is_root 67 rawRoot51 t34 rawRoot51_model_change hEval_t34 c1_sixtySeven_ne_zero

theorem not_sixtySeven_dvd_exponent : ¬ 67 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 67 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q34 : ℤ[X] := X - C t34
def Qquad : ℤ[X] := X ^ 2 + C t34 * X + C 37

lemma Q34_map : Q34.map (Int.castRingHom (ZMod 67)) = X - C (t34 : ZMod 67) := by simp [Q34]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 67)) =
    X ^ 2 + C (t34 : ZMod 67) * X + C 37 := by simp [Qquad, C_ofNat]

def sixtySevenFactors : Multiset ((ZMod 67)[X]) :=
  (X - C (t34 : ZMod 67)) ::ₘ (X ^ 2 + C (t34 : ZMod 67) * X + C 37) ::ₘ 0

lemma h_map_sixtySeven :
    K28Cubic.h.map (Int.castRingHom (ZMod 67)) = sixtySevenFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 67)) =
    (X - C (t34 : ZMod 67)) * ((X ^ 2 + C (t34 : ZMod 67) * X + C 37) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 67) K28Cubic.cubA = 20 by decide,
    show Int.castRingHom (ZMod 67) K28Cubic.cubC = 15 by decide]
  have hlin : (37 : ZMod 67) - 34 ^ 2 = 20 := by decide
  have hconst : -(34 : ZMod 67) * 37 = 15 := by decide
  have hlinC : (C (37 : ZMod 67) : (ZMod 67)[X]) - C (34 : ZMod 67) ^ 2 = C 20 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 67 → (ZMod 67)[X]) hlin
  have hconstC : -(C (34 : ZMod 67) : (ZMod 67)[X]) * C 37 = C 15 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 67 → (ZMod 67)[X]) hconst
  norm_num [t34]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t34 : ZMod 67) * X + C 37).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t34 : ZMod 67) * X + C 37).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 67,
    ¬ (X ^ 2 + C (t34 : ZMod 67) * X + C 37).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t34 : ZMod 67) * X + C 37) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_sixtySeven :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 67))) = sixtySevenFactors := by
  have hi : ∀ q ∈ sixtySevenFactors, Irreducible q := by
    intro q hq
    simp only [sixtySevenFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_sixtySeven, normalizedFactors_prod_eq sixtySevenFactors hi]
  simp only [sixtySevenFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t34 : ZMod 67)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q34_mem : Q34.map (Int.castRingHom (ZMod 67)) ∈
    RingOfIntegers.monicFactorsMod theta 67 := by
  change Q34.map (Int.castRingHom (ZMod 67)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 67)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_sixtySeven]
  simp [sixtySevenFactors, Q34_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 67)) ∈
    RingOfIntegers.monicFactorsMod theta 67 := by
  change Qquad.map (Int.castRingHom (ZMod 67)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 67)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_sixtySeven]
  simp [sixtySevenFactors, Qquad_map]

noncomputable def prime34 : (Ideal.span {(67 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_sixtySeven_dvd_exponent).symm ⟨Q34.map _, Q34_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(67 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_sixtySeven_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime34_eq_span : prime34.1 = Ideal.span {(67 : 𝓞 K28Cubic.K), aeval theta Q34} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_sixtySeven_dvd_exponent Q34_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(67 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_sixtySeven_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t34 : ZMod 67)) ≠
    (X ^ 2 + C (t34 : ZMod 67) * X + C 37) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t34 : ZMod 67) : (ZMod 67)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime34_ramification : prime34.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime34]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_sixtySeven_dvd_exponent Q34_mem, minpoly_theta, Q34_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_sixtySeven, (monic_X_sub_C (t34 : ZMod 67)).normalize_eq_self]
  simp only [sixtySevenFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_sixtySeven_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_sixtySeven, quadratic_monic.normalize_eq_self]
  simp only [sixtySevenFactors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime34_inertia : prime34.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime34]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_sixtySeven_dvd_exponent Q34_mem, Q34_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_sixtySeven_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_sixtySeven_eq :
    (Ideal.span {(67 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime34.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(67 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_sixtySeven_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_sixtySeven_dvd_exponent P' : (ZMod 67)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 67)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_sixtySeven] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_sixtySeven_dvd_exponent P' : (ZMod 67)[X]) = X - C (t34 : ZMod 67) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_sixtySeven_dvd_exponent P' : (ZMod 67)[X]) =
            X ^ 2 + C (t34 : ZMod 67) * X + C 37 := by
      simpa [sixtySevenFactors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime34 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_sixtySeven_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime34, Q34_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_sixtySeven_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime34.2
    · exact primeQuadratic.2

lemma prime34_ne_primeQuadratic : prime34.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime34 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(67 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_sixtySeven_dvd_exponent z : (ZMod 67)[X])) hs
  have he' : Q34.map (Int.castRingHom (ZMod 67)) = Qquad.map (Int.castRingHom (ZMod 67)) := by
    simpa [prime34, primeQuadratic] using he
  rw [Q34_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime34 : prime34.1.absNorm = 67 := by
  letI : prime34.1.LiesOver (Ideal.span {(67 : ℤ)}) := prime34.2.2
  have h := Ideal.pow_inertiaDeg (67 : ℕ) prime34.1
  rw [prime34_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 67 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(67 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (67 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_sixtySeven_isMaximal : (Ideal.span {(67 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (67 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (67 : ℤ))).isMaximal (by simp)

theorem scalar_sixtySeven_factorization :
    Ideal.span {(67 : 𝓞 K28Cubic.K)} = prime34.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(67 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_sixtySeven_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime34_ramification, primeQuadratic_ramification, prime34_ne_primeQuadratic] using hmap

noncomputable def v34 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime34.1
  isPrime := prime34.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime34.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre67 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v34]
def rawOriginalColumn67 : Fin 1 → Nat := ![25]
def rawTag67 : Fin 1 → Nat := ![51]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_sixtySeven_class_relation :
    v34.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime34.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime34.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_sixtySeven_factorization]
  exact ⟨67, rfl⟩

#print axioms Elkies28.K28RawSegment67.rawRoot51_is_root
#print axioms Elkies28.K28RawSegment67.primesOver_sixtySeven_eq
#print axioms Elkies28.K28RawSegment67.absNorm_prime34
#print axioms Elkies28.K28RawSegment67.scalar_sixtySeven_factorization
#print axioms Elkies28.K28RawSegment67.scalar_sixtySeven_class_relation

end
end Elkies28.K28RawSegment67
