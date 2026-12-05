/-
Actual retained factor-base columns 35--37, in literal raw-file order:
`131 r0`, `131 r60`, `131 r95`.  Their translated roots are
respectively 38, 15, 78.  All ideals belong to the genuine maximal
order `𝓞 K28Cubic.K`; the complete split fibre, e=f=1, absolute norms and
the scalar ordinary-class relation at zero-based row 133648 are proved.
No class-group generation or relation-rank assumption is used.
-/
import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawSegment131

noncomputable section

open Elkies28.K28PrimeThree

local instance : Fact (Nat.Prime 131) := ⟨by norm_num⟩

/-- The conductor exponent is coprime to 131, certified by the derivative norm. -/
theorem not_oneHundredThirtyOne_dvd_exponent : ¬ 131 ∣ RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at h'

/-- Actual roots of the translated K28 cubic modulo 131. -/
def t38 : ℤ := 38
def t15 : ℤ := 15
def t78 : ℤ := 78

/-- The literal raw labels `r0`, `r60`, `r95` as residues modulo 131. -/
def rawRoot0 : ZMod 131 := 0
def rawRoot60 : ZMod 131 := 60
def rawRoot95 : ZMod 131 := 95

/-- Evaluation of the translated monic model modulo 131. -/
def hEval (t : ZMod 131) : ZMod 131 :=
  t ^ 3 + (K28Cubic.cubA : ZMod 131) * t + (K28Cubic.cubC : ZMod 131)

/-- Evaluation of the original, nonmonic raw model modulo 131. -/
def rawEval (r : ZMod 131) : ZMod 131 :=
  (K28Cubic.c1 : ZMod 131) * r ^ 3 + (K28Cubic.c2 : ZMod 131) * r ^ 2 +
    (K28Cubic.c3 : ZMod 131) * r + (K28Cubic.c4 : ZMod 131)

/-- The raw/translated model-change identity, valid directly modulo 131.
This is the finite-field version used by the root-labelled factor base. -/
lemma rawEval_model_change (r t : ZMod 131)
    (hrt : -((K28Cubic.c1 : ZMod 131) * r + (K28Cubic.k : ZMod 131)) = t) :
    (K28Cubic.c1 : ZMod 131) ^ 3 * rawEval r = -(K28Cubic.c1 : ZMod 131) * hEval t := by
  rw [← hrt]
  norm_num [rawEval, hEval, K28Cubic.c1, K28Cubic.c2, K28Cubic.c3, K28Cubic.c4,
    K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]
  ring

lemma rawRoot0_model_change :
    -((K28Cubic.c1 : ZMod 131) * rawRoot0 + (K28Cubic.k : ZMod 131)) = t38 := by
  decide
lemma rawRoot60_model_change :
    -((K28Cubic.c1 : ZMod 131) * rawRoot60 + (K28Cubic.k : ZMod 131)) = t15 := by
  decide
lemma rawRoot95_model_change :
    -((K28Cubic.c1 : ZMod 131) * rawRoot95 + (K28Cubic.k : ZMod 131)) = t78 := by
  decide

lemma hEval_t38 : hEval t38 = 0 := by
  decide
lemma hEval_t15 : hEval t15 = 0 := by
  decide
lemma hEval_t78 : hEval t78 = 0 := by
  decide

lemma c1_oneHundredThirtyOne_ne_zero : (K28Cubic.c1 : ZMod 131) ≠ 0 := by
  decide

/-- The raw labels are actual roots of the original raw polynomial modulo 131. -/
theorem rawRoot0_is_root : rawEval rawRoot0 = 0 := by
  have h := rawEval_model_change rawRoot0 t38 rawRoot0_model_change
  rw [hEval_t38, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_oneHundredThirtyOne_ne_zero)
theorem rawRoot60_is_root : rawEval rawRoot60 = 0 := by
  have h := rawEval_model_change rawRoot60 t15 rawRoot60_model_change
  rw [hEval_t15, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_oneHundredThirtyOne_ne_zero)
theorem rawRoot95_is_root : rawEval rawRoot95 = 0 := by
  have h := rawEval_model_change rawRoot95 t78 rawRoot95_model_change
  rw [hEval_t78, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_oneHundredThirtyOne_ne_zero)

/-- Integral lifts of the three linear factors modulo 131. -/
def Q38 : ℤ[X] := X - C t38
def Q15 : ℤ[X] := X - C t15
def Q78 : ℤ[X] := X - C t78

lemma Q38_map : Q38.map (Int.castRingHom (ZMod 131)) = X - C (t38 : ZMod 131) := by
  simp [Q38]
lemma Q15_map : Q15.map (Int.castRingHom (ZMod 131)) = X - C (t15 : ZMod 131) := by
  simp [Q15]
lemma Q78_map : Q78.map (Int.castRingHom (ZMod 131)) = X - C (t78 : ZMod 131) := by
  simp [Q78]

/-- The full three-factor decomposition; its primes are the three retained
primes above 131 in the scalar raw row, in the literal raw-root order. -/
def oneHundredThirtyOneFactors : Multiset ((ZMod 131)[X]) :=
  (X - C (t38 : ZMod 131)) ::ₘ (X - C (t15 : ZMod 131)) ::ₘ
    (X - C (t78 : ZMod 131)) ::ₘ 0

lemma h_map_oneHundredThirtyOne :
    K28Cubic.h.map (Int.castRingHom (ZMod 131)) = oneHundredThirtyOneFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 131)) =
    (X - C (t38 : ZMod 131)) * ((X - C (t15 : ZMod 131)) *
      ((X - C (t78 : ZMod 131)) * 1))
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 131) K28Cubic.cubA = 119 by decide,
    show Int.castRingHom (ZMod 131) K28Cubic.cubC = 80 by decide]
  norm_num [t38, t15, t78]
  have hsum : (38 : ZMod 131) + 15 + 78 = 0 := by decide
  have hsumC : (C (38 : ZMod 131) : (ZMod 131)[X]) + C 15 + C 78 = 0 := by
    simpa only [C_add, C_0] using congrArg (C : ZMod 131 → (ZMod 131)[X]) hsum
  have hpair : (38 : ZMod 131) * 15 + 38 * 78 + 15 * 78 = 119 := by decide
  have hpairC : (C (38 : ZMod 131) : (ZMod 131)[X]) * C 15 + C 38 * C 78 +
      C 15 * C 78 = C 119 := by
    simpa only [C_add, C_mul] using congrArg (C : ZMod 131 → (ZMod 131)[X]) hpair
  have hprod : (38 : ZMod 131) * 15 * 78 = -80 := by decide
  have hprodC : (C (38 : ZMod 131) : (ZMod 131)[X]) * C 15 * C 78 = -C 80 := by
    simpa only [C_mul, C_neg] using congrArg (C : ZMod 131 → (ZMod 131)[X]) hprod
  linear_combination X ^ 2 * hsumC - X * hpairC + hprodC

lemma normalizedFactors_h_map_oneHundredThirtyOne :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 131))) = oneHundredThirtyOneFactors := by
  have hi : ∀ q ∈ oneHundredThirtyOneFactors, Irreducible q := by
    intro q hq
    simp only [oneHundredThirtyOneFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
  rw [h_map_oneHundredThirtyOne, normalizedFactors_prod_eq oneHundredThirtyOneFactors hi]
  simp only [oneHundredThirtyOneFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t38 : ZMod 131)).normalize_eq_self,
    (monic_X_sub_C (t15 : ZMod 131)).normalize_eq_self,
    (monic_X_sub_C (t78 : ZMod 131)).normalize_eq_self]

lemma Q38_mem : Q38.map (Int.castRingHom (ZMod 131)) ∈
    RingOfIntegers.monicFactorsMod theta 131 := by
  change Q38.map (Int.castRingHom (ZMod 131)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 131)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredThirtyOne]
  simp [oneHundredThirtyOneFactors, Q38_map]

lemma Q15_mem : Q15.map (Int.castRingHom (ZMod 131)) ∈
    RingOfIntegers.monicFactorsMod theta 131 := by
  change Q15.map (Int.castRingHom (ZMod 131)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 131)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredThirtyOne]
  simp [oneHundredThirtyOneFactors, Q15_map]

lemma Q78_mem : Q78.map (Int.castRingHom (ZMod 131)) ∈
    RingOfIntegers.monicFactorsMod theta 131 := by
  change Q78.map (Int.castRingHom (ZMod 131)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 131)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_oneHundredThirtyOne]
  simp [oneHundredThirtyOneFactors, Q78_map]

/-- Genuine prime ideals of the maximal order associated to the three roots. -/
noncomputable def prime38 : (Ideal.span {(131 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredThirtyOne_dvd_exponent).symm ⟨Q38.map _, Q38_mem⟩
noncomputable def prime15 : (Ideal.span {(131 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredThirtyOne_dvd_exponent).symm ⟨Q15.map _, Q15_mem⟩
noncomputable def prime78 : (Ideal.span {(131 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_oneHundredThirtyOne_dvd_exponent).symm ⟨Q78.map _, Q78_mem⟩

lemma prime38_eq_span : prime38.1 = Ideal.span
    {(131 : 𝓞 K28Cubic.K), aeval theta Q38} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredThirtyOne_dvd_exponent Q38_mem
lemma prime15_eq_span : prime15.1 = Ideal.span
    {(131 : 𝓞 K28Cubic.K), aeval theta Q15} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredThirtyOne_dvd_exponent Q15_mem
lemma prime78_eq_span : prime78.1 = Ideal.span
    {(131 : 𝓞 K28Cubic.K), aeval theta Q78} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_oneHundredThirtyOne_dvd_exponent Q78_mem

lemma hmap_oneHundredThirtyOne_ne_zero : K28Cubic.h.map (Int.castRingHom (ZMod 131)) ≠ 0 :=
  (K28Cubic.h_monic.map _).ne_zero

lemma factors38_15_ne : (X - C (t38 : ZMod 131)) ≠ X - C (t15 : ZMod 131) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t38 : ZMod 131) = t15 := by simpa using h'
  exact (by decide : (t38 : ZMod 131) ≠ t15) he
lemma factors38_78_ne : (X - C (t38 : ZMod 131)) ≠ X - C (t78 : ZMod 131) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t38 : ZMod 131) = t78 := by simpa using h'
  exact (by decide : (t38 : ZMod 131) ≠ t78) he
lemma factors15_78_ne : (X - C (t15 : ZMod 131)) ≠ X - C (t78 : ZMod 131) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t15 : ZMod 131) = t78 := by simpa using h'
  exact (by decide : (t15 : ZMod 131) ≠ t78) he

lemma root38_ne_root15 : (t38 : ZMod 131) ≠ t15 := by decide
lemma root38_ne_root78 : (t38 : ZMod 131) ≠ t78 := by decide
lemma root15_ne_root78 : (t15 : ZMod 131) ≠ t78 := by decide

lemma prime38_ramification : prime38.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime38]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredThirtyOne_dvd_exponent Q38_mem, minpoly_theta, Q38_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_oneHundredThirtyOne, (monic_X_sub_C (t38 : ZMod 131)).normalize_eq_self]
  simp only [oneHundredThirtyOneFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne factors38_15_ne,
    Multiset.count_cons_of_ne factors38_78_ne, Multiset.count_zero]

lemma prime15_ramification : prime15.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime15]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredThirtyOne_dvd_exponent Q15_mem, minpoly_theta, Q15_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_oneHundredThirtyOne, (monic_X_sub_C (t15 : ZMod 131)).normalize_eq_self]
  simp only [oneHundredThirtyOneFactors]
  rw [Multiset.count_cons_of_ne factors38_15_ne.symm, Multiset.count_cons_self,
    Multiset.count_cons_of_ne factors15_78_ne, Multiset.count_zero]

lemma prime78_ramification : prime78.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime78]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredThirtyOne_dvd_exponent Q78_mem, minpoly_theta, Q78_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_oneHundredThirtyOne, (monic_X_sub_C (t78 : ZMod 131)).normalize_eq_self]
  simp only [oneHundredThirtyOneFactors]
  rw [Multiset.count_cons_of_ne factors38_78_ne.symm,
    Multiset.count_cons_of_ne factors15_78_ne.symm, Multiset.count_cons_self,
    Multiset.count_zero]

lemma prime38_inertia : prime38.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime38]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredThirtyOne_dvd_exponent Q38_mem, Q38_map, natDegree_X_sub_C]
lemma prime15_inertia : prime15.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime15]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredThirtyOne_dvd_exponent Q15_mem, Q15_map, natDegree_X_sub_C]
lemma prime78_inertia : prime78.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime78]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_oneHundredThirtyOne_dvd_exponent Q78_mem, Q78_map, natDegree_X_sub_C]

/-- The three displayed ideals exhaust the fibre above 131. -/
lemma primesOver_oneHundredThirtyOne_eq :
    (Ideal.span {(131 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {prime38.1, prime15.1, prime78.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(131 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredThirtyOne_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredThirtyOne_dvd_exponent P' : (ZMod 131)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map
          (Int.castRingHom (ZMod 131)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_oneHundredThirtyOne] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_oneHundredThirtyOne_dvd_exponent P' : (ZMod 131)[X]) =
          X - C (t38 : ZMod 131) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredThirtyOne_dvd_exponent P' : (ZMod 131)[X]) = X - C (t15 : ZMod 131) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredThirtyOne_dvd_exponent P' : (ZMod 131)[X]) = X - C (t78 : ZMod 131) := by
      simpa [oneHundredThirtyOneFactors] using hf
    rcases hf' with h17 | h19 | h21
    · have hs : P' = prime38 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredThirtyOne_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime38, Q38_map] using h17
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = prime15 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredThirtyOne_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime15, Q15_map] using h19
      exact Or.inr (Or.inl (congrArg Subtype.val hs))
    · have hs : P' = prime78 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_oneHundredThirtyOne_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime78, Q78_map] using h21
      exact Or.inr (Or.inr (congrArg Subtype.val hs))
  · intro hP
    rcases hP with rfl | hP
    · exact prime38.2
    rcases hP with rfl | hP
    · exact prime15.2
    subst P
    exact prime78.2

lemma prime38_ne_prime15 : prime38.1 ≠ prime15.1 := by
  intro h
  have hs : prime38 = prime15 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(131 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredThirtyOne_dvd_exponent z : (ZMod 131)[X])) hs
  have he' : Q38.map (Int.castRingHom (ZMod 131)) = Q15.map (Int.castRingHom (ZMod 131)) := by
    simpa [prime38, prime15] using he
  rw [Q38_map, Q15_map] at he'
  exact factors38_15_ne he'
lemma prime38_ne_prime78 : prime38.1 ≠ prime78.1 := by
  intro h
  have hs : prime38 = prime78 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(131 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredThirtyOne_dvd_exponent z : (ZMod 131)[X])) hs
  have he' : Q38.map (Int.castRingHom (ZMod 131)) = Q78.map (Int.castRingHom (ZMod 131)) := by
    simpa [prime38, prime78] using he
  rw [Q38_map, Q78_map] at he'
  exact factors38_78_ne he'
lemma prime15_ne_prime78 : prime15.1 ≠ prime78.1 := by
  intro h
  have hs : prime15 = prime78 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(131 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_oneHundredThirtyOne_dvd_exponent z : (ZMod 131)[X])) hs
  have he' : Q15.map (Int.castRingHom (ZMod 131)) = Q78.map (Int.castRingHom (ZMod 131)) := by
    simpa [prime15, prime78] using he
  rw [Q15_map, Q78_map] at he'
  exact factors15_78_ne he'

lemma absNorm_prime38 : prime38.1.absNorm = 131 := by
  letI : prime38.1.LiesOver (Ideal.span {(131 : ℤ)}) := prime38.2.2
  have h := Ideal.pow_inertiaDeg (131 : ℕ) prime38.1
  rw [prime38_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime15 : prime15.1.absNorm = 131 := by
  letI : prime15.1.LiesOver (Ideal.span {(131 : ℤ)}) := prime15.2.2
  have h := Ideal.pow_inertiaDeg (131 : ℕ) prime15.1
  rw [prime15_inertia, pow_one] at h
  exact h.symm

lemma absNorm_prime78 : prime78.1.absNorm = 131 := by
  letI : prime78.1.LiesOver (Ideal.span {(131 : ℤ)}) := prime78.2.2
  have h := Ideal.pow_inertiaDeg (131 : ℕ) prime78.1
  rw [prime78_inertia, pow_one] at h
  exact h.symm

local instance span_oneHundredThirtyOne_isMaximal : (Ideal.span {(131 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (131 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (131 : ℤ))).isMaximal (by simp)

/-- The literal ideal identity behind raw relation row 133648. -/
theorem scalar_oneHundredThirtyOne_factorization :
    Ideal.span {(131 : 𝓞 K28Cubic.K)} = prime38.1 * prime15.1 * prime78.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(131 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_oneHundredThirtyOne_eq, Set.toFinset_insert,
    Set.toFinset_singleton] at hmap
  simpa [prime38_ramification, prime15_ramification, prime78_ramification,
    prime38_ne_prime15, prime38_ne_prime78, prime15_ne_prime78, mul_assoc] using hmap

/-- The same three primes as height-one spectrum points. -/
noncomputable def v38 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime38.1
  isPrime := prime38.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime38.2
noncomputable def v15 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime15.1
  isPrime := prime15.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime15.2
noncomputable def v78 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime78.1
  isPrime := prime78.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime78.2

/-- The induced relation in the genuine ordinary ideal class group, using
Mathlib's ideal-class map directly. -/
theorem mk0_prime38_mul_prime15_mul_prime78 :
    ClassGroup.mk0 ⟨prime38.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime38.2)⟩ *
    ClassGroup.mk0 ⟨prime15.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime15.2)⟩ *
    ClassGroup.mk0 ⟨prime78.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime78.2)⟩ = 1 := by
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime38.1 * prime15.1 * prime78.1).IsPrincipal
  rw [← scalar_oneHundredThirtyOne_factorization]
  exact ⟨131, rfl⟩

/-- Additive `hA` shape for the scalar raw row: all three retained
coordinates have coefficient one and their sum vanishes. -/
theorem raw_row_133648_additive :
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime38.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime38.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime15.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime15.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime78.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime78.2)⟩) = 0 := by
  simp only [one_zsmul]
  change Additive.ofMul (ClassGroup.mk0 ⟨prime38.1, _⟩ *
    ClassGroup.mk0 ⟨prime15.1, _⟩ * ClassGroup.mk0 ⟨prime78.1, _⟩) = Additive.ofMul 1
  rw [mk0_prime38_mul_prime15_mul_prime78]

/-- The three raw columns in their literal raw-file order. -/
noncomputable def rawFibre131 : Fin 3 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![v38, v15, v78]

/-- Their zero-based positions and `r`-labels in `Columns.txt`. -/
def rawOriginalColumn131 : Fin 3 → Nat := ![35, 36, 37]
def rawTag131 : Fin 3 → Nat := ![0, 60, 95]

@[simp] lemma rawOriginalColumn131_apply : rawOriginalColumn131 = ![35, 36, 37] := rfl
@[simp] lemma rawTag131_apply : rawTag131 = ![0, 60, 95] := rfl

/-- The scalar row transported with both its finite index family and its raw
ordering retained; no unordered fibre permutation is hidden. -/
theorem raw_row_133648_family :
    (1 : ℤ) • Additive.ofMul (rawFibre131 0).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre131 1).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre131 2).classGroupMk = 0 := by
  simpa [rawFibre131, HeightOneSpectrum.classGroupMk, v38, v15, v78] using raw_row_133648_additive

#print axioms Elkies28.K28RawSegment131.rawEval_model_change
#print axioms Elkies28.K28RawSegment131.rawRoot0_is_root
#print axioms Elkies28.K28RawSegment131.rawRoot60_is_root
#print axioms Elkies28.K28RawSegment131.rawRoot95_is_root
#print axioms Elkies28.K28RawSegment131.not_oneHundredThirtyOne_dvd_exponent
#print axioms Elkies28.K28RawSegment131.h_map_oneHundredThirtyOne
#print axioms Elkies28.K28RawSegment131.primesOver_oneHundredThirtyOne_eq
#print axioms Elkies28.K28RawSegment131.scalar_oneHundredThirtyOne_factorization
#print axioms Elkies28.K28RawSegment131.mk0_prime38_mul_prime15_mul_prime78
#print axioms Elkies28.K28RawSegment131.raw_row_133648_additive
#print axioms Elkies28.K28RawSegment131.raw_row_133648_family

#print axioms Elkies28.K28RawSegment131.absNorm_prime38
#print axioms Elkies28.K28RawSegment131.absNorm_prime15
#print axioms Elkies28.K28RawSegment131.absNorm_prime78

end
end Elkies28.K28RawSegment131
