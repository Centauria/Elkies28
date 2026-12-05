import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment173

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 173) := ⟨by norm_num⟩

/-- Raw zero-based column 44 is `173 r133`; its translated root is 93. -/
def rawRoot133 : ZMod 173 := 133
def t93 : ℤ := 93

lemma rawRoot133_model_change :
    -((K28Cubic.c1 : ZMod 173) * rawRoot133 + (K28Cubic.k : ZMod 173)) = t93 := by decide
lemma hEval_t93 : hEval 173 t93 = 0 := by decide
lemma c1_p173_ne_zero : (K28Cubic.c1 : ZMod 173) ≠ 0 := by decide

theorem rawRoot133_is_root : rawEval 173 rawRoot133 = 0 :=
  rawRoot_is_root 173 rawRoot133 t93 rawRoot133_model_change hEval_t93 c1_p173_ne_zero

theorem not_p173_dvd_exponent : ¬ 173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q93 : ℤ[X] := X - C t93
def Qquad : ℤ[X] := X ^ 2 + C t93 * X + C 16

lemma Q93_map : Q93.map (Int.castRingHom (ZMod 173)) = X - C (t93 : ZMod 173) := by simp [Q93]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 173)) =
    X ^ 2 + C (t93 : ZMod 173) * X + C 16 := by simp [Qquad, C_ofNat]

def p173Factors : Multiset ((ZMod 173)[X]) :=
  (X - C (t93 : ZMod 173)) ::ₘ (X ^ 2 + C (t93 : ZMod 173) * X + C 16) ::ₘ 0

lemma h_map_p173 :
    K28Cubic.h.map (Int.castRingHom (ZMod 173)) = p173Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 173)) =
    (X - C (t93 : ZMod 173)) * ((X ^ 2 + C (t93 : ZMod 173) * X + C 16) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 173) K28Cubic.cubA = 17 by decide,
    show Int.castRingHom (ZMod 173) K28Cubic.cubC = 69 by decide]
  have hlin : (16 : ZMod 173) - 93 ^ 2 = 17 := by decide
  have hconst : -(93 : ZMod 173) * 16 = 69 := by decide
  have hlinC : (C (16 : ZMod 173) : (ZMod 173)[X]) - C (93 : ZMod 173) ^ 2 = C 17 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 173 → (ZMod 173)[X]) hlin
  have hconstC : -(C (93 : ZMod 173) : (ZMod 173)[X]) * C 16 = C 69 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 173 → (ZMod 173)[X]) hconst
  norm_num [t93]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t93 : ZMod 173) * X + C 16).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t93 : ZMod 173) * X + C 16).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 173,
    ¬ (X ^ 2 + C (t93 : ZMod 173) * X + C 16).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t93 : ZMod 173) * X + C 16) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p173 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 173))) = p173Factors := by
  have hi : ∀ q ∈ p173Factors, Irreducible q := by
    intro q hq
    simp only [p173Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p173, normalizedFactors_prod_eq p173Factors hi]
  simp only [p173Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t93 : ZMod 173)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q93_mem : Q93.map (Int.castRingHom (ZMod 173)) ∈
    RingOfIntegers.monicFactorsMod theta 173 := by
  change Q93.map (Int.castRingHom (ZMod 173)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 173)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p173]
  simp [p173Factors, Q93_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 173)) ∈
    RingOfIntegers.monicFactorsMod theta 173 := by
  change Qquad.map (Int.castRingHom (ZMod 173)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 173)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p173]
  simp [p173Factors, Qquad_map]

noncomputable def prime93 : (Ideal.span {(173 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p173_dvd_exponent).symm ⟨Q93.map _, Q93_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(173 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p173_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime93_eq_span : prime93.1 = Ideal.span {(173 : 𝓞 K28Cubic.K), aeval theta Q93} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p173_dvd_exponent Q93_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(173 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p173_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t93 : ZMod 173)) ≠
    (X ^ 2 + C (t93 : ZMod 173) * X + C 16) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t93 : ZMod 173) : (ZMod 173)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime93_ramification : prime93.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime93]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p173_dvd_exponent Q93_mem, minpoly_theta, Q93_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p173, (monic_X_sub_C (t93 : ZMod 173)).normalize_eq_self]
  simp only [p173Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p173_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p173, quadratic_monic.normalize_eq_self]
  simp only [p173Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime93_inertia : prime93.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime93]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p173_dvd_exponent Q93_mem, Q93_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p173_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p173_eq :
    (Ideal.span {(173 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime93.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(173 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p173_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p173_dvd_exponent P' : (ZMod 173)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 173)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p173] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p173_dvd_exponent P' : (ZMod 173)[X]) = X - C (t93 : ZMod 173) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p173_dvd_exponent P' : (ZMod 173)[X]) =
            X ^ 2 + C (t93 : ZMod 173) * X + C 16 := by
      simpa [p173Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime93 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p173_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime93, Q93_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p173_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime93.2
    · exact primeQuadratic.2

lemma prime93_ne_primeQuadratic : prime93.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime93 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(173 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p173_dvd_exponent z : (ZMod 173)[X])) hs
  have he' : Q93.map (Int.castRingHom (ZMod 173)) = Qquad.map (Int.castRingHom (ZMod 173)) := by
    simpa [prime93, primeQuadratic] using he
  rw [Q93_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime93 : prime93.1.absNorm = 173 := by
  letI : prime93.1.LiesOver (Ideal.span {(173 : ℤ)}) := prime93.2.2
  have h := Ideal.pow_inertiaDeg (173 : ℕ) prime93.1
  rw [prime93_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 173 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(173 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (173 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p173_isMaximal : (Ideal.span {(173 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (173 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (173 : ℤ))).isMaximal (by simp)

theorem scalar_p173_factorization :
    Ideal.span {(173 : 𝓞 K28Cubic.K)} = prime93.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(173 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p173_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime93_ramification, primeQuadratic_ramification, prime93_ne_primeQuadratic] using hmap

noncomputable def v93 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime93.1
  isPrime := prime93.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime93.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre173 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v93]
def rawOriginalColumn173 : Fin 1 → Nat := ![44]
def rawTag173 : Fin 1 → Nat := ![133]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p173_class_relation :
    v93.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime93.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime93.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p173_factorization]
  exact ⟨173, rfl⟩

#print axioms Elkies28.K28RawSegment173.rawRoot133_is_root
#print axioms Elkies28.K28RawSegment173.primesOver_p173_eq
#print axioms Elkies28.K28RawSegment173.absNorm_prime93
#print axioms Elkies28.K28RawSegment173.scalar_p173_factorization
#print axioms Elkies28.K28RawSegment173.scalar_p173_class_relation

end
end Elkies28.K28RawSegment173
