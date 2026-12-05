import K28RawSegmentCommon

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment239

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

local instance : Fact (Nat.Prime 239) := ⟨by norm_num⟩

/-- Raw zero-based column 53 is `239 r43`; its translated root is 190. -/
def rawRoot43 : ZMod 239 := 43
def t190 : ℤ := 190

lemma rawRoot43_model_change :
    -((K28Cubic.c1 : ZMod 239) * rawRoot43 + (K28Cubic.k : ZMod 239)) = t190 := by decide
lemma hEval_t190 : hEval 239 t190 = 0 := by decide
lemma c1_p239_ne_zero : (K28Cubic.c1 : ZMod 239) ≠ 0 := by decide

theorem rawRoot43_is_root : rawEval 239 rawRoot43 = 0 :=
  rawRoot_is_root 239 rawRoot43 t190 rawRoot43_model_change hEval_t190 c1_p239_ne_zero

theorem not_p239_dvd_exponent : ¬ 239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

/-- The linear retained factor and its irreducible quadratic complement. -/
def Q190 : ℤ[X] := X - C t190
def Qquad : ℤ[X] := X ^ 2 + C t190 * X + C 63

lemma Q190_map : Q190.map (Int.castRingHom (ZMod 239)) = X - C (t190 : ZMod 239) := by simp [Q190]
lemma Qquad_map : Qquad.map (Int.castRingHom (ZMod 239)) =
    X ^ 2 + C (t190 : ZMod 239) * X + C 63 := by simp [Qquad, C_ofNat]

def p239Factors : Multiset ((ZMod 239)[X]) :=
  (X - C (t190 : ZMod 239)) ::ₘ (X ^ 2 + C (t190 : ZMod 239) * X + C 63) ::ₘ 0

lemma h_map_p239 :
    K28Cubic.h.map (Int.castRingHom (ZMod 239)) = p239Factors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 239)) =
    (X - C (t190 : ZMod 239)) * ((X ^ 2 + C (t190 : ZMod 239) * X + C 63) * 1)
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 239) K28Cubic.cubA = 52 by decide,
    show Int.castRingHom (ZMod 239) K28Cubic.cubC = 219 by decide]
  have hlin : (63 : ZMod 239) - 190 ^ 2 = 52 := by decide
  have hconst : -(190 : ZMod 239) * 63 = 219 := by decide
  have hlinC : (C (63 : ZMod 239) : (ZMod 239)[X]) - C (190 : ZMod 239) ^ 2 = C 52 := by
    simpa only [C_sub, C_pow] using congrArg (C : ZMod 239 → (ZMod 239)[X]) hlin
  have hconstC : -(C (190 : ZMod 239) : (ZMod 239)[X]) * C 63 = C 219 := by
    simpa only [C_neg, C_mul] using congrArg (C : ZMod 239 → (ZMod 239)[X]) hconst
  norm_num [t190]
  linear_combination -X * hlinC - hconstC

lemma quadratic_monic : (X ^ 2 + C (t190 : ZMod 239) * X + C 63).Monic := by monicity!
lemma quadratic_natDegree : (X ^ 2 + C (t190 : ZMod 239) * X + C 63).natDegree = 2 := by
  compute_degree!
lemma quadratic_no_root : ∀ x : ZMod 239,
    ¬ (X ^ 2 + C (t190 : ZMod 239) * X + C 63).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide
lemma quadratic_irreducible : Irreducible (X ^ 2 + C (t190 : ZMod 239) * X + C 63) := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    quadratic_monic ?_ ?_).mpr ?_
  · rw [quadratic_natDegree]
  · rw [quadratic_natDegree]
    norm_num
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots quadratic_monic.ne_zero] at hr
    exact quadratic_no_root r hr

lemma normalizedFactors_h_map_p239 :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 239))) = p239Factors := by
  have hi : ∀ q ∈ p239Factors, Irreducible q := by
    intro q hq
    simp only [p239Factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C _
    · exact quadratic_irreducible
  rw [h_map_p239, normalizedFactors_prod_eq p239Factors hi]
  simp only [p239Factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t190 : ZMod 239)).normalize_eq_self, quadratic_monic.normalize_eq_self]

lemma Q190_mem : Q190.map (Int.castRingHom (ZMod 239)) ∈
    RingOfIntegers.monicFactorsMod theta 239 := by
  change Q190.map (Int.castRingHom (ZMod 239)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 239)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p239]
  simp [p239Factors, Q190_map]
lemma Qquad_mem : Qquad.map (Int.castRingHom (ZMod 239)) ∈
    RingOfIntegers.monicFactorsMod theta 239 := by
  change Qquad.map (Int.castRingHom (ZMod 239)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 239)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_p239]
  simp [p239Factors, Qquad_map]

noncomputable def prime190 : (Ideal.span {(239 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p239_dvd_exponent).symm ⟨Q190.map _, Q190_mem⟩
noncomputable def primeQuadratic : (Ideal.span {(239 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_p239_dvd_exponent).symm ⟨Qquad.map _, Qquad_mem⟩

lemma prime190_eq_span : prime190.1 = Ideal.span {(239 : 𝓞 K28Cubic.K), aeval theta Q190} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p239_dvd_exponent Q190_mem
lemma primeQuadratic_eq_span : primeQuadratic.1 =
    Ideal.span {(239 : 𝓞 K28Cubic.K), aeval theta Qquad} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_p239_dvd_exponent Qquad_mem

lemma linear_ne_quadratic : (X - C (t190 : ZMod 239)) ≠
    (X ^ 2 + C (t190 : ZMod 239) * X + C 63) := by
  intro h
  have h' := congrArg Polynomial.natDegree h
  have hlin : (X - C (t190 : ZMod 239) : (ZMod 239)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, quadratic_natDegree] at h'
  norm_num at h'

lemma prime190_ramification : prime190.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime190]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p239_dvd_exponent Q190_mem, minpoly_theta, Q190_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_p239, (monic_X_sub_C (t190 : ZMod 239)).normalize_eq_self]
  simp only [p239Factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne linear_ne_quadratic,
    Multiset.count_zero]
lemma primeQuadratic_ramification : primeQuadratic.1.ramificationIdx ℤ = 1 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p239_dvd_exponent Qquad_mem, minpoly_theta, Qquad_map,
    multiplicity_eq_count_normalizedFactors quadratic_irreducible,
    normalizedFactors_h_map_p239, quadratic_monic.normalize_eq_self]
  simp only [p239Factors]
  rw [Multiset.count_cons_of_ne linear_ne_quadratic.symm, Multiset.count_cons_self,
    Multiset.count_zero]
lemma prime190_inertia : prime190.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime190]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p239_dvd_exponent Q190_mem, Q190_map, natDegree_X_sub_C]
lemma primeQuadratic_inertia : primeQuadratic.1.inertiaDeg ℤ = 2 := by
  dsimp only [primeQuadratic]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_p239_dvd_exponent Qquad_mem, Qquad_map, quadratic_natDegree]

lemma primesOver_p239_eq :
    (Ideal.span {(239 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {prime190.1, primeQuadratic.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(239 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p239_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p239_dvd_exponent P' : (ZMod 239)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod 239)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_p239] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_p239_dvd_exponent P' : (ZMod 239)[X]) = X - C (t190 : ZMod 239) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p239_dvd_exponent P' : (ZMod 239)[X]) =
            X ^ 2 + C (t190 : ZMod 239) * X + C 63 := by
      simpa [p239Factors] using hf
    rcases hf' with hlin | hquad
    · have hs : P' = prime190 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p239_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime190, Q190_map] using hlin
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = primeQuadratic := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_p239_dvd_exponent).injective
        apply Subtype.ext
        simpa [primeQuadratic, Qquad_map] using hquad
      exact Or.inr (congrArg Subtype.val hs)
  · intro hP
    rcases hP with rfl | rfl
    · exact prime190.2
    · exact primeQuadratic.2

lemma prime190_ne_primeQuadratic : prime190.1 ≠ primeQuadratic.1 := by
  intro h
  have hs : prime190 = primeQuadratic := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(239 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_p239_dvd_exponent z : (ZMod 239)[X])) hs
  have he' : Q190.map (Int.castRingHom (ZMod 239)) = Qquad.map (Int.castRingHom (ZMod 239)) := by
    simpa [prime190, primeQuadratic] using he
  rw [Q190_map, Qquad_map] at he'
  exact linear_ne_quadratic he'

lemma absNorm_prime190 : prime190.1.absNorm = 239 := by
  letI : prime190.1.LiesOver (Ideal.span {(239 : ℤ)}) := prime190.2.2
  have h := Ideal.pow_inertiaDeg (239 : ℕ) prime190.1
  rw [prime190_inertia, pow_one] at h
  exact h.symm
lemma absNorm_primeQuadratic : primeQuadratic.1.absNorm = 239 ^ 2 := by
  letI : primeQuadratic.1.LiesOver (Ideal.span {(239 : ℤ)}) := primeQuadratic.2.2
  have h := Ideal.pow_inertiaDeg (239 : ℕ) primeQuadratic.1
  rw [primeQuadratic_inertia] at h
  exact h.symm

local instance span_p239_isMaximal : (Ideal.span {(239 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (239 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (239 : ℤ))).isMaximal (by simp)

theorem scalar_p239_factorization :
    Ideal.span {(239 : 𝓞 K28Cubic.K)} = prime190.1 * primeQuadratic.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(239 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_p239_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [prime190_ramification, primeQuadratic_ramification, prime190_ne_primeQuadratic] using hmap

noncomputable def v190 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime190.1
  isPrime := prime190.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime190.2
noncomputable def vQuadratic : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeQuadratic.1
  isPrime := primeQuadratic.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeQuadratic.2

/-- Literal retained-column indexing; the quadratic complement is not retained. -/
noncomputable def rawFibre239 : Fin 1 → HeightOneSpectrum (𝓞 K28Cubic.K) := ![v190]
def rawOriginalColumn239 : Fin 1 → Nat := ![53]
def rawTag239 : Fin 1 → Nat := ![43]

/-- The scalar principal relation, with the degree-two complement explicit. -/
theorem scalar_p239_class_relation :
    v190.classGroupMk * vQuadratic.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨prime190.1, _⟩ * ClassGroup.mk0 ⟨primeQuadratic.1, _⟩ = 1
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime190.1 * primeQuadratic.1).IsPrincipal
  rw [← scalar_p239_factorization]
  exact ⟨239, rfl⟩

#print axioms Elkies28.K28RawSegment239.rawRoot43_is_root
#print axioms Elkies28.K28RawSegment239.primesOver_p239_eq
#print axioms Elkies28.K28RawSegment239.absNorm_prime190
#print axioms Elkies28.K28RawSegment239.scalar_p239_factorization
#print axioms Elkies28.K28RawSegment239.scalar_p239_class_relation

end
end Elkies28.K28RawSegment239
