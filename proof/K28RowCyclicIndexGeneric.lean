import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Elkies28.GenericCyclicIndex
open scoped BigOperators Matrix

/-- The primitive cofactor equation needed to obtain an integer kernel
identity for a lattice class.  It does not itself assert saturation. -/
structure CofactorKernelCertificate {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℤ) (a : n → ℤ) (d : ℤ) where
  det_ne_zero : B.det ≠ 0
  coefficients : n → ℤ
  row_relation : ∀ i, ∑ j, coefficients j * B j i = d * a i
  bezout : ∃ r : ℤ, ∃ q : n → ℤ, r * d + ∑ i, q i * coefficients i = 1

/-- An explicit Bezout certificate for coprimality of `d` with all entries `c`. -/
def PrimitiveAlong {n : Type*} [Fintype n] (d : ℤ) (c : n → ℤ) : Prop :=
  ∃ r : ℤ, ∃ q : n → ℤ, r * d + ∑ i, q i * c i = 1

private theorem rowCombination_eq_transpose_mulVec {n : Type*} [Fintype n]
    (B : Matrix n n ℤ) (k : n → ℤ) :
    ∑ j, k j • B j = Bᵀ.mulVec k := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _)

/-- Exact order of a class modulo a nonsingular integral row lattice.
This is an independent generic theorem: it supplies no actual unit saturation
or numerical K28 conclusion.  The row relation is `Bᵀ *ᵥ c = d • a` and the
Bezout relation is part of the input data. -/
theorem addOrderOf_mk_of_row_eq_smul_of_primitiveAlong
    {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℤ) (a c : n → ℤ) (d : ℤ)
    (hB : B.det ≠ 0) (hBca : Bᵀ.mulVec c = d • a)
    (hprimitive : PrimitiveAlong d c) :
    addOrderOf (Submodule.Quotient.mk a :
      (n → ℤ) ⧸ Submodule.span ℤ (Set.range B)) = d.natAbs := by
  let Λ : Submodule ℤ (n → ℤ) := Submodule.span ℤ (Set.range B)
  let x : (n → ℤ) ⧸ Λ := Submodule.Quotient.mk a
  have hdet : d • a = ∑ j, c j • B j := by
    rw [← hBca]
    exact (rowCombination_eq_transpose_mulVec B c).symm
  have hd_zero : d • x = 0 := by
    rw [← Submodule.Quotient.mk_smul]
    change (Submodule.Quotient.mk (d • a) : (n → ℤ) ⧸ Λ) = 0
    rw [hdet, Submodule.Quotient.mk_eq_zero]
    change (∑ j, c j • B j) ∈ Submodule.span ℤ (Set.range B)
    exact Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))
  have hdvd (z : ℤ) (hzero_z : z • x = 0) : d ∣ z := by
    have hzero : (Submodule.Quotient.mk (z • a) : (n → ℤ) ⧸ Λ) = 0 := by
      rw [Submodule.Quotient.mk_smul]
      exact hzero_z
    have hzmem : (z • a : n → ℤ) ∈ Λ := (Submodule.Quotient.mk_eq_zero Λ).mp hzero
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hzmem
    obtain ⟨r, q, hq⟩ := hprimitive
    have hcoord : d • k = z • c := by
      let C := Bᵀ
      have hC : C.det ≠ 0 := by simpa [C] using hB
      have hm : C.adjugate * C = C.det • (1 : Matrix n n ℤ) := Matrix.adjugate_mul C
      apply smul_right_injective _ hC
      calc
        C.det • d • k = d • (C.det • k) := by rw [smul_comm]
        _ = C.adjugate *ᵥ (C *ᵥ (d • k)) := by
          rw [Matrix.mulVec_mulVec, hm]
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
          rw [smul_comm]
        _ = C.adjugate *ᵥ (z • (d • a)) := by
          rw [rowCombination_eq_transpose_mulVec] at hk
          have h₁ : C *ᵥ (d • k) = z • (d • a) := by
            change Bᵀ *ᵥ (d • k) = z • (d • a)
            rw [Matrix.mulVec_smul, hk, smul_comm]
          rw [h₁]
        _ = C.adjugate *ᵥ (z • (Bᵀ *ᵥ c)) := by rw [← hBca]
        _ = C.adjugate *ᵥ (z • (C *ᵥ c)) := rfl
        _ = z • (C.adjugate *ᵥ (C *ᵥ c)) := by rw [Matrix.mulVec_smul]
        _ = z • (C.det • c) := by rw [Matrix.mulVec_mulVec, hm]; simp
        _ = C.det • z • c := by rw [smul_comm]
    refine ⟨r * z + ∑ i, q i * k i, ?_⟩
    calc
      z = z * (r * d + ∑ i, q i * c i) := by rw [hq, mul_one]
      _ = d * (r * z + ∑ i, q i * k i) := by
        simp_rw [mul_add, Finset.mul_sum]
        apply congrArg₂ (· + ·) (by ring)
        apply Finset.sum_congr rfl
        intro i _
        have hi := congrFun hcoord i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        calc
          z * (q i * c i) = q i * (z * c i) := by ring
          _ = q i * (d * k i) := by rw [← hi]
          _ = d * (q i * k i) := by ring
  have habs : (d.natAbs : ℤ) • x = 0 := by
    rcases Int.natAbs_eq d with hd | hd
    · rw [← hd]
      exact hd_zero
    · rw [show (d.natAbs : ℤ) = -d by rw [hd]; simp]
      rw [neg_smul, hd_zero, neg_zero]
  have hupper : addOrderOf x ∣ d.natAbs := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    exact habs
  apply Nat.dvd_antisymm hupper
  obtain ⟨m, hm⟩ := hdvd (addOrderOf x : ℤ) (by
    rw [Nat.cast_smul_eq_nsmul]
    exact addOrderOf_nsmul_eq_zero x)
  exact Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr ⟨m, hm⟩)

/-- A certificate gives the exact primitive denominator, with no hidden
Smith normal form or numeric values. -/
theorem addOrderOf_mk_of_cofactorKernelCertificate
    {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℤ} {a : n → ℤ} {d : ℤ}
    (cert : CofactorKernelCertificate B a d) :
    addOrderOf (Submodule.Quotient.mk a :
      (n → ℤ) ⧸ Submodule.span ℤ (Set.range B)) = d.natAbs := by
  apply addOrderOf_mk_of_row_eq_smul_of_primitiveAlong B a cert.coefficients d
    cert.det_ne_zero _ cert.bezout
  funext i
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm] using cert.row_relation i

/-- A generic exact kernel characterization, intended for the compact relIndex
argument.  This implication is what inputs of concrete cofactor certificates
have to establish; the reverse is proved by `addOrderOf` divisibility. -/
def HasExactIntegerKernel {V : Type*} [AddCommGroup V]
    (L : AddSubgroup V) (a : V) (d : ℤ) : Prop :=
  ∀ z : ℤ, z • a ∈ L ↔ d ∣ z

/-- Exact additive order follows from the integer kernel identity.  The case
`d = 0` correctly allows infinite order. -/
theorem addOrderOf_mk_eq_natAbs_of_hasExactIntegerKernel
    {V : Type*} [AddCommGroup V] (L : AddSubgroup V) (a : V) (d : ℤ)
    (h : HasExactIntegerKernel L a d) :
    addOrderOf (QuotientAddGroup.mk' L a) = d.natAbs := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    have hz : (d.natAbs : ℤ) • a ∈ L := (h _).mpr (Int.dvd_natAbs.mpr (dvd_refl d))
    have hz' := (QuotientAddGroup.eq_zero_iff (x := (d.natAbs : ℤ) • a)).mpr hz
    simpa using hz'
  · have hk : (addOrderOf (QuotientAddGroup.mk' L a) : ℤ) • a ∈ L := by
      apply (QuotientAddGroup.eq_zero_iff (x := (addOrderOf (QuotientAddGroup.mk' L a) : ℤ) • a)).mp
      simpa [Nat.cast_smul_eq_nsmul ℤ] using addOrderOf_nsmul_eq_zero (QuotientAddGroup.mk' L a)
    exact Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr ((h _).mp hk))

#print axioms addOrderOf_mk_of_row_eq_smul_of_primitiveAlong
#print axioms addOrderOf_mk_of_cofactorKernelCertificate
#print axioms addOrderOf_mk_eq_natAbs_of_hasExactIntegerKernel

end Elkies28.GenericCyclicIndex
