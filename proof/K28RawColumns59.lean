/-
An actual maximal-order transport for the three raw factor-base columns
`59 r22`, `59 r42`, `59 r58` (zero-based columns 22--24), and their scalar
principal relation at zero-based row 133646.

The translated-cubic roots associated with the raw labels are respectively
49, 26, 43.  Thus this file also records the missing raw-root/model-change
semantics, not merely an unordered fibre cover.  All ideals are in the genuine
maximal order `𝓞 K28Cubic.K`; Kummer--Dedekind is applied only after proving
that 59 is coprime to the conductor exponent.  No class-group generation input
or relation-rank assumption is used.
-/

import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawColumns59

noncomputable section

open Elkies28.K28PrimeThree

local instance : Fact (Nat.Prime 59) := ⟨by norm_num⟩

/-- The conductor exponent is coprime to 59, certified by the derivative norm. -/
theorem not_fiftyNine_dvd_exponent : ¬ 59 ∣ RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at h'

/-- Actual roots of the translated K28 cubic modulo 59. -/
def t22 : ℤ := 49
def t42 : ℤ := 26
def t58 : ℤ := 43

/-- The literal raw labels `r22`, `r42`, `r58` as residues modulo 59. -/
def rawRoot22 : ZMod 59 := 22
def rawRoot42 : ZMod 59 := 42
def rawRoot58 : ZMod 59 := 58

/-- Evaluation of the translated monic model modulo 59. -/
def hEval (t : ZMod 59) : ZMod 59 :=
  t ^ 3 + (K28Cubic.cubA : ZMod 59) * t + (K28Cubic.cubC : ZMod 59)

/-- Evaluation of the original, nonmonic raw model modulo 59. -/
def rawEval (r : ZMod 59) : ZMod 59 :=
  (K28Cubic.c1 : ZMod 59) * r ^ 3 + (K28Cubic.c2 : ZMod 59) * r ^ 2 +
    (K28Cubic.c3 : ZMod 59) * r + (K28Cubic.c4 : ZMod 59)

/-- The raw/translated model-change identity, valid directly modulo 59.
This is the finite-field version used by the root-labelled factor base. -/
lemma rawEval_model_change (r t : ZMod 59)
    (hrt : -((K28Cubic.c1 : ZMod 59) * r + (K28Cubic.k : ZMod 59)) = t) :
    (K28Cubic.c1 : ZMod 59) ^ 3 * rawEval r = -(K28Cubic.c1 : ZMod 59) * hEval t := by
  rw [← hrt]
  norm_num [rawEval, hEval, K28Cubic.c1, K28Cubic.c2, K28Cubic.c3, K28Cubic.c4,
    K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]
  ring

lemma rawRoot22_model_change :
    -((K28Cubic.c1 : ZMod 59) * rawRoot22 + (K28Cubic.k : ZMod 59)) = t22 := by
  decide
lemma rawRoot42_model_change :
    -((K28Cubic.c1 : ZMod 59) * rawRoot42 + (K28Cubic.k : ZMod 59)) = t42 := by
  decide
lemma rawRoot58_model_change :
    -((K28Cubic.c1 : ZMod 59) * rawRoot58 + (K28Cubic.k : ZMod 59)) = t58 := by
  decide

lemma hEval_t22 : hEval t22 = 0 := by
  decide
lemma hEval_t42 : hEval t42 = 0 := by
  decide
lemma hEval_t58 : hEval t58 = 0 := by
  decide

lemma c1_fiftyNine_ne_zero : (K28Cubic.c1 : ZMod 59) ≠ 0 := by
  decide

/-- The raw labels are actual roots of the original raw polynomial modulo 59. -/
theorem rawRoot22_is_root : rawEval rawRoot22 = 0 := by
  have h := rawEval_model_change rawRoot22 t22 rawRoot22_model_change
  rw [hEval_t22, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_fiftyNine_ne_zero)
theorem rawRoot42_is_root : rawEval rawRoot42 = 0 := by
  have h := rawEval_model_change rawRoot42 t42 rawRoot42_model_change
  rw [hEval_t42, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_fiftyNine_ne_zero)
theorem rawRoot58_is_root : rawEval rawRoot58 = 0 := by
  have h := rawEval_model_change rawRoot58 t58 rawRoot58_model_change
  rw [hEval_t58, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_fiftyNine_ne_zero)

/-- Integral lifts of the three linear factors modulo 59. -/
def Q22 : ℤ[X] := X - C t22
def Q42 : ℤ[X] := X - C t42
def Q58 : ℤ[X] := X - C t58

lemma Q22_map : Q22.map (Int.castRingHom (ZMod 59)) = X - C (t22 : ZMod 59) := by
  simp [Q22]
lemma Q42_map : Q42.map (Int.castRingHom (ZMod 59)) = X - C (t42 : ZMod 59) := by
  simp [Q42]
lemma Q58_map : Q58.map (Int.castRingHom (ZMod 59)) = X - C (t58 : ZMod 59) := by
  simp [Q58]

/-- The full three-factor decomposition; its primes are the three retained
primes above 59 in the scalar raw row, in the literal raw-root order. -/
def fiftyNineFactors : Multiset ((ZMod 59)[X]) :=
  (X - C (t22 : ZMod 59)) ::ₘ (X - C (t42 : ZMod 59)) ::ₘ
    (X - C (t58 : ZMod 59)) ::ₘ 0

lemma h_map_fiftyNine :
    K28Cubic.h.map (Int.castRingHom (ZMod 59)) = fiftyNineFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 59)) =
    (X - C (t22 : ZMod 59)) * ((X - C (t42 : ZMod 59)) *
      ((X - C (t58 : ZMod 59)) * 1))
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 59) K28Cubic.cubA = 15 by decide,
    show Int.castRingHom (ZMod 59) K28Cubic.cubC = 29 by decide]
  norm_num [t22, t42, t58]
  have hsum : (49 : ZMod 59) + 26 + 43 = 0 := by decide
  have hsumC : (C (49 : ZMod 59) : (ZMod 59)[X]) + C 26 + C 43 = 0 := by
    simpa only [C_add, C_0] using congrArg (C : ZMod 59 → (ZMod 59)[X]) hsum
  have hpair : (49 : ZMod 59) * 26 + 49 * 43 + 26 * 43 = 15 := by decide
  have hpairC : (C (49 : ZMod 59) : (ZMod 59)[X]) * C 26 + C 49 * C 43 +
      C 26 * C 43 = C 15 := by
    simpa only [C_add, C_mul] using congrArg (C : ZMod 59 → (ZMod 59)[X]) hpair
  have hprod : (49 : ZMod 59) * 26 * 43 = -29 := by decide
  have hprodC : (C (49 : ZMod 59) : (ZMod 59)[X]) * C 26 * C 43 = -C 29 := by
    simpa only [C_mul, C_neg] using congrArg (C : ZMod 59 → (ZMod 59)[X]) hprod
  linear_combination X ^ 2 * hsumC - X * hpairC + hprodC

lemma normalizedFactors_h_map_fiftyNine :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 59))) = fiftyNineFactors := by
  have hi : ∀ q ∈ fiftyNineFactors, Irreducible q := by
    intro q hq
    simp only [fiftyNineFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
  rw [h_map_fiftyNine, normalizedFactors_prod_eq fiftyNineFactors hi]
  simp only [fiftyNineFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (t22 : ZMod 59)).normalize_eq_self,
    (monic_X_sub_C (t42 : ZMod 59)).normalize_eq_self,
    (monic_X_sub_C (t58 : ZMod 59)).normalize_eq_self]

lemma Q22_mem : Q22.map (Int.castRingHom (ZMod 59)) ∈
    RingOfIntegers.monicFactorsMod theta 59 := by
  change Q22.map (Int.castRingHom (ZMod 59)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 59)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_fiftyNine]
  simp [fiftyNineFactors, Q22_map]

lemma Q42_mem : Q42.map (Int.castRingHom (ZMod 59)) ∈
    RingOfIntegers.monicFactorsMod theta 59 := by
  change Q42.map (Int.castRingHom (ZMod 59)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 59)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_fiftyNine]
  simp [fiftyNineFactors, Q42_map]

lemma Q58_mem : Q58.map (Int.castRingHom (ZMod 59)) ∈
    RingOfIntegers.monicFactorsMod theta 59 := by
  change Q58.map (Int.castRingHom (ZMod 59)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 59)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_fiftyNine]
  simp [fiftyNineFactors, Q58_map]

/-- Genuine prime ideals of the maximal order associated to the three roots. -/
noncomputable def prime22 : (Ideal.span {(59 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_fiftyNine_dvd_exponent).symm ⟨Q22.map _, Q22_mem⟩
noncomputable def prime42 : (Ideal.span {(59 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_fiftyNine_dvd_exponent).symm ⟨Q42.map _, Q42_mem⟩
noncomputable def prime58 : (Ideal.span {(59 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_fiftyNine_dvd_exponent).symm ⟨Q58.map _, Q58_mem⟩

lemma prime22_eq_span : prime22.1 = Ideal.span
    {(59 : 𝓞 K28Cubic.K), aeval theta Q22} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_fiftyNine_dvd_exponent Q22_mem
lemma prime42_eq_span : prime42.1 = Ideal.span
    {(59 : 𝓞 K28Cubic.K), aeval theta Q42} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_fiftyNine_dvd_exponent Q42_mem
lemma prime58_eq_span : prime58.1 = Ideal.span
    {(59 : 𝓞 K28Cubic.K), aeval theta Q58} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_fiftyNine_dvd_exponent Q58_mem

lemma hmap_fiftyNine_ne_zero : K28Cubic.h.map (Int.castRingHom (ZMod 59)) ≠ 0 :=
  (K28Cubic.h_monic.map _).ne_zero

lemma factors22_42_ne : (X - C (t22 : ZMod 59)) ≠ X - C (t42 : ZMod 59) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t22 : ZMod 59) = t42 := by simpa using h'
  exact (by decide : (t22 : ZMod 59) ≠ t42) he
lemma factors22_58_ne : (X - C (t22 : ZMod 59)) ≠ X - C (t58 : ZMod 59) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t22 : ZMod 59) = t58 := by simpa using h'
  exact (by decide : (t22 : ZMod 59) ≠ t58) he
lemma factors42_58_ne : (X - C (t42 : ZMod 59)) ≠ X - C (t58 : ZMod 59) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (t42 : ZMod 59) = t58 := by simpa using h'
  exact (by decide : (t42 : ZMod 59) ≠ t58) he

lemma root22_ne_root42 : (t22 : ZMod 59) ≠ t42 := by decide
lemma root22_ne_root58 : (t22 : ZMod 59) ≠ t58 := by decide
lemma root42_ne_root58 : (t42 : ZMod 59) ≠ t58 := by decide

lemma prime22_ramification : prime22.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime22]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fiftyNine_dvd_exponent Q22_mem, minpoly_theta, Q22_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_fiftyNine, (monic_X_sub_C (t22 : ZMod 59)).normalize_eq_self]
  simp only [fiftyNineFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne factors22_42_ne,
    Multiset.count_cons_of_ne factors22_58_ne, Multiset.count_zero]

lemma prime42_ramification : prime42.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime42]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fiftyNine_dvd_exponent Q42_mem, minpoly_theta, Q42_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_fiftyNine, (monic_X_sub_C (t42 : ZMod 59)).normalize_eq_self]
  simp only [fiftyNineFactors]
  rw [Multiset.count_cons_of_ne factors22_42_ne.symm, Multiset.count_cons_self,
    Multiset.count_cons_of_ne factors42_58_ne, Multiset.count_zero]

lemma prime58_ramification : prime58.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime58]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fiftyNine_dvd_exponent Q58_mem, minpoly_theta, Q58_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_fiftyNine, (monic_X_sub_C (t58 : ZMod 59)).normalize_eq_self]
  simp only [fiftyNineFactors]
  rw [Multiset.count_cons_of_ne factors22_58_ne.symm,
    Multiset.count_cons_of_ne factors42_58_ne.symm, Multiset.count_cons_self,
    Multiset.count_zero]

lemma prime22_inertia : prime22.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime22]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fiftyNine_dvd_exponent Q22_mem, Q22_map, natDegree_X_sub_C]
lemma prime42_inertia : prime42.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime42]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fiftyNine_dvd_exponent Q42_mem, Q42_map, natDegree_X_sub_C]
lemma prime58_inertia : prime58.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime58]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fiftyNine_dvd_exponent Q58_mem, Q58_map, natDegree_X_sub_C]

/-- The three displayed ideals exhaust the fibre above 59. -/
lemma primesOver_fiftyNine_eq :
    (Ideal.span {(59 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {prime22.1, prime42.1, prime58.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(59 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_fiftyNine_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_fiftyNine_dvd_exponent P' : (ZMod 59)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map
          (Int.castRingHom (ZMod 59)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_fiftyNine] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_fiftyNine_dvd_exponent P' : (ZMod 59)[X]) =
          X - C (t22 : ZMod 59) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_fiftyNine_dvd_exponent P' : (ZMod 59)[X]) = X - C (t42 : ZMod 59) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_fiftyNine_dvd_exponent P' : (ZMod 59)[X]) = X - C (t58 : ZMod 59) := by
      simpa [fiftyNineFactors] using hf
    rcases hf' with h17 | h19 | h21
    · have hs : P' = prime22 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_fiftyNine_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime22, Q22_map] using h17
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = prime42 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_fiftyNine_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime42, Q42_map] using h19
      exact Or.inr (Or.inl (congrArg Subtype.val hs))
    · have hs : P' = prime58 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_fiftyNine_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime58, Q58_map] using h21
      exact Or.inr (Or.inr (congrArg Subtype.val hs))
  · intro hP
    rcases hP with rfl | hP
    · exact prime22.2
    rcases hP with rfl | hP
    · exact prime42.2
    subst P
    exact prime58.2

lemma prime22_ne_prime42 : prime22.1 ≠ prime42.1 := by
  intro h
  have hs : prime22 = prime42 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(59 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_fiftyNine_dvd_exponent z : (ZMod 59)[X])) hs
  have he' : Q22.map (Int.castRingHom (ZMod 59)) = Q42.map (Int.castRingHom (ZMod 59)) := by
    simpa [prime22, prime42] using he
  rw [Q22_map, Q42_map] at he'
  exact factors22_42_ne he'
lemma prime22_ne_prime58 : prime22.1 ≠ prime58.1 := by
  intro h
  have hs : prime22 = prime58 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(59 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_fiftyNine_dvd_exponent z : (ZMod 59)[X])) hs
  have he' : Q22.map (Int.castRingHom (ZMod 59)) = Q58.map (Int.castRingHom (ZMod 59)) := by
    simpa [prime22, prime58] using he
  rw [Q22_map, Q58_map] at he'
  exact factors22_58_ne he'
lemma prime42_ne_prime58 : prime42.1 ≠ prime58.1 := by
  intro h
  have hs : prime42 = prime58 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(59 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_fiftyNine_dvd_exponent z : (ZMod 59)[X])) hs
  have he' : Q42.map (Int.castRingHom (ZMod 59)) = Q58.map (Int.castRingHom (ZMod 59)) := by
    simpa [prime42, prime58] using he
  rw [Q42_map, Q58_map] at he'
  exact factors42_58_ne he'

local instance span_fiftyNine_isMaximal : (Ideal.span {(59 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (59 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (59 : ℤ))).isMaximal (by simp)

/-- The literal ideal identity behind raw relation row 133646. -/
theorem scalar_fiftyNine_factorization :
    Ideal.span {(59 : 𝓞 K28Cubic.K)} = prime22.1 * prime42.1 * prime58.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(59 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_fiftyNine_eq, Set.toFinset_insert,
    Set.toFinset_singleton] at hmap
  simpa [prime22_ramification, prime42_ramification, prime58_ramification,
    prime22_ne_prime42, prime22_ne_prime58, prime42_ne_prime58, mul_assoc] using hmap

/-- The same three primes as height-one spectrum points. -/
noncomputable def v22 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime22.1
  isPrime := prime22.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime22.2
noncomputable def v42 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime42.1
  isPrime := prime42.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime42.2
noncomputable def v58 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime58.1
  isPrime := prime58.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime58.2

/-- The induced relation in the genuine ordinary ideal class group, using
Mathlib's ideal-class map directly. -/
theorem mk0_prime22_mul_prime42_mul_prime58 :
    ClassGroup.mk0 ⟨prime22.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime22.2)⟩ *
    ClassGroup.mk0 ⟨prime42.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime42.2)⟩ *
    ClassGroup.mk0 ⟨prime58.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime58.2)⟩ = 1 := by
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime22.1 * prime42.1 * prime58.1).IsPrincipal
  rw [← scalar_fiftyNine_factorization]
  exact ⟨59, rfl⟩

/-- Additive `hA` shape for the scalar raw row: all three retained
coordinates have coefficient one and their sum vanishes. -/
theorem raw_row_133646_additive :
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime22.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime22.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime42.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime42.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime58.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime58.2)⟩) = 0 := by
  simp only [one_zsmul]
  change Additive.ofMul (ClassGroup.mk0 ⟨prime22.1, _⟩ *
    ClassGroup.mk0 ⟨prime42.1, _⟩ * ClassGroup.mk0 ⟨prime58.1, _⟩) = Additive.ofMul 1
  rw [mk0_prime22_mul_prime42_mul_prime58]

/-- The three raw columns in their literal raw-file order. -/
noncomputable def rawFibre59 : Fin 3 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![v22, v42, v58]

/-- Their zero-based positions and `r`-labels in `Columns.txt`. -/
def rawOriginalColumn59 : Fin 3 → Nat := ![22, 23, 24]
def rawTag59 : Fin 3 → Nat := ![22, 42, 58]

@[simp] lemma rawOriginalColumn59_apply : rawOriginalColumn59 = ![22, 23, 24] := rfl
@[simp] lemma rawTag59_apply : rawTag59 = ![22, 42, 58] := rfl

/-- The scalar row transported with both its finite index family and its raw
ordering retained; no unordered fibre permutation is hidden. -/
theorem raw_row_133646_family :
    (1 : ℤ) • Additive.ofMul (rawFibre59 0).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre59 1).classGroupMk +
    (1 : ℤ) • Additive.ofMul (rawFibre59 2).classGroupMk = 0 := by
  simpa [rawFibre59, HeightOneSpectrum.classGroupMk, v22, v42, v58] using raw_row_133646_additive

#print axioms Elkies28.K28RawColumns59.rawEval_model_change
#print axioms Elkies28.K28RawColumns59.rawRoot22_is_root
#print axioms Elkies28.K28RawColumns59.rawRoot42_is_root
#print axioms Elkies28.K28RawColumns59.rawRoot58_is_root
#print axioms Elkies28.K28RawColumns59.not_fiftyNine_dvd_exponent
#print axioms Elkies28.K28RawColumns59.h_map_fiftyNine
#print axioms Elkies28.K28RawColumns59.primesOver_fiftyNine_eq
#print axioms Elkies28.K28RawColumns59.scalar_fiftyNine_factorization
#print axioms Elkies28.K28RawColumns59.mk0_prime22_mul_prime42_mul_prime58
#print axioms Elkies28.K28RawColumns59.raw_row_133646_additive
#print axioms Elkies28.K28RawColumns59.raw_row_133646_family

end
end Elkies28.K28RawColumns59
