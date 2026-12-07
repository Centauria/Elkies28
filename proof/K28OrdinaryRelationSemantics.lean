import K28RawColumns59
import K28ScalarFortyOne

/-!
The genuine two-row ordinary-class presentation supplied by the scalar
relations above 41 and 59.  Columns are kept in raw `Columns.txt` order:
`41 r17`, `41 r19`, `41 r21`, `59 r22`, `59 r42`, `59 r58`.
The corresponding translated-cubic roots are respectively
`32,0,9,49,26,43` (these are not GP positional labels).

This file proves relation/kernel semantics only.  It does not claim that the
six primes generate the class group, nor that the two relations exhaust its
kernel.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28OrdinaryRelationSemantics

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28ScalarRelations Elkies28.K28RawColumns59

local instance : Fact (Nat.Prime 41) := ⟨by norm_num⟩

/-- Evaluation of the original nonmonic raw model modulo 41. -/
def rawEval41 (r : ZMod 41) : ZMod 41 :=
  (K28Cubic.c1 : ZMod 41) * r ^ 3 + (K28Cubic.c2 : ZMod 41) * r ^ 2 +
    (K28Cubic.c3 : ZMod 41) * r + (K28Cubic.c4 : ZMod 41)

/-- Evaluation of the translated monic model modulo 41. -/
def translatedEval41 (t : ZMod 41) : ZMod 41 :=
  t ^ 3 + (K28Cubic.cubA : ZMod 41) * t + (K28Cubic.cubC : ZMod 41)

lemma rawEval41_model_change (r t : ZMod 41)
    (hrt : -((K28Cubic.c1 : ZMod 41) * r + (K28Cubic.k : ZMod 41)) = t) :
    (K28Cubic.c1 : ZMod 41) ^ 3 * rawEval41 r =
      -(K28Cubic.c1 : ZMod 41) * translatedEval41 t := by
  rw [← hrt]
  norm_num [rawEval41, translatedEval41, K28Cubic.c1, K28Cubic.c2,
    K28Cubic.c3, K28Cubic.c4, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]
  ring

lemma c1_fortyOne_ne_zero : (K28Cubic.c1 : ZMod 41) ≠ 0 := by decide

lemma raw17_to_translated32 :
    -((K28Cubic.c1 : ZMod 41) * (17 : ZMod 41) + K28Cubic.k) = (r32 : ZMod 41) := by
  decide
lemma raw19_to_translated0 :
    -((K28Cubic.c1 : ZMod 41) * (19 : ZMod 41) + K28Cubic.k) = (r0 : ZMod 41) := by
  decide
lemma raw21_to_translated9 :
    -((K28Cubic.c1 : ZMod 41) * (21 : ZMod 41) + K28Cubic.k) = (r9 : ZMod 41) := by
  decide

lemma translatedEval41_root32 : translatedEval41 (r32 : ZMod 41) = 0 := by decide
lemma translatedEval41_root0 : translatedEval41 (r0 : ZMod 41) = 0 := by decide
lemma translatedEval41_root9 : translatedEval41 (r9 : ZMod 41) = 0 := by decide

/-- The literal raw labels are roots, with their translated prime assignments
identified by the explicit substitution above. -/
theorem rawRoot17_is_root : rawEval41 17 = 0 := by
  have h := rawEval41_model_change 17 (r32 : ZMod 41) raw17_to_translated32
  rw [translatedEval41_root32, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_fortyOne_ne_zero)

theorem rawRoot19_is_root : rawEval41 19 = 0 := by
  have h := rawEval41_model_change 19 (r0 : ZMod 41) raw19_to_translated0
  rw [translatedEval41_root0, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_fortyOne_ne_zero)

theorem rawRoot21_is_root : rawEval41 21 = 0 := by
  have h := rawEval41_model_change 21 (r9 : ZMod 41) raw21_to_translated9
  rw [translatedEval41_root9, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 c1_fortyOne_ne_zero)

/-- Literal raw `r`-tags in the same column order. -/
def rawTag6 : Fin 6 → ℕ := ![17, 19, 21, 22, 42, 58]

/-- The six genuine maximal-order primes, in literal raw-column order.  In
particular, column 17 is `v32`, not `v0`; the translated roots are `32,0,9`. -/
noncomputable def ordinaryPrime6 : Fin 6 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![v32, v0, v9, v22, v42, v58]

/-- Their classes in the genuine ordinary ideal class group. -/
noncomputable def ordinaryClass6 : Fin 6 → Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  fun i => Additive.ofMul (ordinaryPrime6 i).classGroupMk

/-- Zero-based raw (and retained) column numbers.  No zero column occurs this
early in `Columns.txt`; the first deleted zero column is above 504817. -/
def rawColumn6 : Fin 6 → ℕ := ![17, 18, 19, 22, 23, 24]

lemma rawColumn6_lt (i : Fin 6) : rawColumn6 i < 92638 := by
  fin_cases i <;> decide

/-- Exact embedding into the 92638 retained coordinates. -/
def retainedColumn6 : Fin 6 ↪ Fin 92638 where
  toFun i := ⟨rawColumn6 i, rawColumn6_lt i⟩
  inj' := by
    intro i j hij
    have h : rawColumn6 i = rawColumn6 j := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp_all [rawColumn6]

/-- The actual integer raw row 133645, placed in the six verified columns. -/
def rawRow133645 : Fin 6 → ℤ := ![1, 1, 1, 0, 0, 0]

/-- The actual integer raw row 133646, placed in the six verified columns. -/
def rawRow133646 : Fin 6 → ℤ := ![0, 0, 0, 1, 1, 1]

/-- The two-row relation matrix, with rows in raw-file order. -/
def rawMatrix2x6 : Matrix (Fin 2) (Fin 6) ℤ :=
  ![rawRow133645, rawRow133646]

/-- The free-class map on these six actual ideal classes. -/
noncomputable def ordinaryPi6 : (Fin 6 → ℤ) →ₗ[ℤ]
    Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  ∑ i, (LinearMap.proj i).smulRight (ordinaryClass6 i)

lemma ordinaryPi6_apply (x : Fin 6 → ℤ) :
    ordinaryPi6 x = ∑ i, x i • ordinaryClass6 i := by
  simp [ordinaryPi6]

/-- The scalar relation above 41 in literal raw-column order `r17,r19,r21`,
hence in translated-prime order `v32,v0,v9`. -/
theorem raw_row_133645_raw_order :
    (1 : ℤ) • Additive.ofMul v32.classGroupMk +
      (1 : ℤ) • Additive.ofMul v0.classGroupMk +
        (1 : ℤ) • Additive.ofMul v9.classGroupMk = 0 := by
  have h : (1 : ℤ) • Additive.ofMul v0.classGroupMk +
      (1 : ℤ) • Additive.ofMul v9.classGroupMk +
        (1 : ℤ) • Additive.ofMul v32.classGroupMk = 0 := by
    simpa [IsDedekindDomain.HeightOneSpectrum.classGroupMk,
      v0, v9, v32] using raw_row_133645_additive
  calc
    _ = (1 : ℤ) • Additive.ofMul v0.classGroupMk +
        (1 : ℤ) • Additive.ofMul v9.classGroupMk +
          (1 : ℤ) • Additive.ofMul v32.classGroupMk := by ac_rfl
    _ = 0 := h

/-- Raw row 133645 lies in the kernel of the genuine class presentation. -/
theorem ordinaryPi6_rawRow133645 : ordinaryPi6 rawRow133645 = 0 := by
  rw [ordinaryPi6_apply, Fin.sum_univ_six]
  simpa [rawRow133645, ordinaryClass6, ordinaryPrime6] using raw_row_133645_raw_order

/-- Raw row 133646 lies in the kernel of the genuine class presentation. -/
theorem ordinaryPi6_rawRow133646 : ordinaryPi6 rawRow133646 = 0 := by
  rw [ordinaryPi6_apply, Fin.sum_univ_six]
  simpa [rawRow133646, ordinaryClass6, ordinaryPrime6,
    IsDedekindDomain.HeightOneSpectrum.classGroupMk,
    v22, v42, v58] using raw_row_133646_additive

/-- The actual `hA` statement for the verified two-row matrix. -/
theorem rawMatrix2x6_relations (i : Fin 2) :
    ∑ j, rawMatrix2x6 i j • ordinaryClass6 j = 0 := by
  have h : ordinaryPi6 (rawMatrix2x6 i) = 0 := by
    fin_cases i
    · exact ordinaryPi6_rawRow133645
    · exact ordinaryPi6_rawRow133646
  simpa only [ordinaryPi6_apply] using h

/-- The two actual relation rows are integrally independent.  Evaluation at
raw local coordinates 0 and 3 isolates the coefficients respectively. -/
theorem rawMatrix2x6_linearIndependent : LinearIndependent ℤ rawMatrix2x6 := by
  unfold rawMatrix2x6
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg (0 : Fin 6)
  have h3 := congrFun hg (3 : Fin 6)
  fin_cases i
  · simpa [rawMatrix2x6, rawRow133645, rawRow133646, Fin.sum_univ_two] using h0
  · simpa [rawMatrix2x6, rawRow133645, rawRow133646, Fin.sum_univ_two] using h3

/-- The same independence remains true after the coefficient map to `ZMod 2`;
thus these genuine class relations contribute two independent rows to the
mod-two relation matrix, rather than only to an integral formal module. -/
theorem rawMatrix2x6_linearIndependent_modTwo :
    LinearIndependent (ZMod 2) (rawMatrix2x6.map (Int.castRingHom (ZMod 2))) := by
  change LinearIndependent (ZMod 2)
    (fun i j => (Int.castRingHom (ZMod 2)) (rawMatrix2x6 i j))
  unfold rawMatrix2x6
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg (0 : Fin 6)
  have h3 := congrFun hg (3 : Fin 6)
  fin_cases i
  · simpa [rawMatrix2x6, rawRow133645, rawRow133646, Fin.sum_univ_two] using h0
  · simpa [rawMatrix2x6, rawRow133645, rawRow133646, Fin.sum_univ_two] using h3

/-- The actual integral relation submodule generated by the two raw rows. -/
def rawRelationSubmodule : Submodule ℤ (Fin 6 → ℤ) :=
  Submodule.span ℤ (Set.range rawMatrix2x6)

/-- Exact kernel inclusion: every integral consequence of rows 133645 and
133646 is a genuine ordinary-class relation. -/
theorem rawRelationSubmodule_le_ker : rawRelationSubmodule ≤ LinearMap.ker ordinaryPi6 := by
  rw [rawRelationSubmodule, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  change ordinaryPi6 (rawMatrix2x6 i) = 0
  fin_cases i
  · exact ordinaryPi6_rawRow133645
  · exact ordinaryPi6_rawRow133646

/-- The induced map from the genuine finitely presented quotient.  This is a
producer of presentation semantics; its injectivity is deliberately not
asserted, since that would require the missing complementary exactness input. -/
noncomputable def ordinaryPresentedPi6 :
    ((Fin 6 → ℤ) ⧸ rawRelationSubmodule) →ₗ[ℤ]
      Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  Submodule.liftQ rawRelationSubmodule ordinaryPi6 rawRelationSubmodule_le_ker

lemma ordinaryPresentedPi6_mk (x : Fin 6 → ℤ) :
    ordinaryPresentedPi6 (Submodule.Quotient.mk x) = ordinaryPi6 x := rfl

#print rawColumn6
#print rawTag6
#print ordinaryPrime6
#print rawMatrix2x6
#print sig rawEval41_model_change
#print sig raw17_to_translated32
#print sig raw19_to_translated0
#print sig raw21_to_translated9
#print sig rawRoot17_is_root
#print sig rawRoot19_is_root
#print sig rawRoot21_is_root
#print sig ordinaryPi6
#print sig retainedColumn6
#print sig rawMatrix2x6_relations
#print sig raw_row_133645_raw_order
#print sig ordinaryPi6_rawRow133645
#print sig ordinaryPi6_rawRow133646
#print sig rawMatrix2x6_linearIndependent
#print sig rawMatrix2x6_linearIndependent_modTwo
#print sig rawRelationSubmodule_le_ker
#print sig ordinaryPresentedPi6
#print axioms rawEval41_model_change
#print axioms raw17_to_translated32
#print axioms raw19_to_translated0
#print axioms raw21_to_translated9
#print axioms rawRoot17_is_root
#print axioms rawRoot19_is_root
#print axioms rawRoot21_is_root
#print axioms ordinaryPi6
#print axioms rawMatrix2x6_relations
#print axioms raw_row_133645_raw_order
#print axioms ordinaryPi6_rawRow133645
#print axioms ordinaryPi6_rawRow133646
#print axioms rawMatrix2x6_linearIndependent
#print axioms rawMatrix2x6_linearIndependent_modTwo
#print axioms rawRelationSubmodule_le_ker
#print axioms ordinaryPresentedPi6

end
end Elkies28.K28OrdinaryRelationSemantics
