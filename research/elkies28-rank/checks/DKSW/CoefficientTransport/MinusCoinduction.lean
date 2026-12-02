import CoefficientCoinduction

/-!
# The signed minus-group-ring dual dictionary

The identity-coset coordinate gives a trace on `minusGroupRing O G c`.  Each
inverse-coset basis vector has diagonal trace `±1`; normalizing by that same
sign gives a Frobenius dual family.  No inversion of 2 is used.  Hence the
new `dualCoinductionEquiv` applies to the actual minus coefficient ring.
-/

noncomputable section

namespace DKSW.Lemma421.Coefficient

open New.BrumerStark
open scoped BigOperators MonoidAlgebra Classical

/-- The identity-coset coordinate on the signed minus group ring. -/
def minusGroupRingTrace (O G : Type) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) :
    minusGroupRing O G c →ₗ[O] O :=
  (retainedMinusGroupRingBasis O G hc2 hc1).coord 1

@[simp] lemma minusGroupRingTrace_basis (O G : Type) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (q : G ⧸ Subgroup.zpowers c) :
    minusGroupRingTrace O G hc2 hc1 (retainedMinusGroupRingBasis O G hc2 hc1 q) =
      if q = 1 then 1 else 0 := by
  classical
  simp [minusGroupRingTrace, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- A monomial in the quotient is a sign times its representative basis vector. -/
lemma minus_mk_single_eq_sign_smul_basis (O G : Type) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (g : G) (r : O) :
    Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})
        (MonoidAlgebra.single g r) =
      ((if g = Quotient.out (QuotientGroup.mk (s := Subgroup.zpowers c) g) then 1 else -1) * r) •
        retainedMinusGroupRingBasis O G hc2 hc1
          (QuotientGroup.mk (s := Subgroup.zpowers c) g) := by
  classical
  let C : Subgroup G := Subgroup.zpowers c
  let s : G ⧸ C → G := Quotient.out
  have hs_mk (q : G ⧸ C) : QuotientGroup.mk (s := C) (s q) = q := Quotient.out_eq q
  have hC_elem : ∀ x ∈ C, x = 1 ∨ x = c := by
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [show k + k = 2 * k by ring, zpow_mul, zpow_ofNat, sq, hc2, one_zpow]
    · right; rw [zpow_add, zpow_mul, zpow_ofNat, sq, hc2, one_zpow, one_mul, zpow_one]
  have hmem : (s (QuotientGroup.mk (s := C) g))⁻¹ * g ∈ C := by
    rw [← QuotientGroup.eq, hs_mk]
  rcases hC_elem _ hmem with h1 | h2
  · have hg : g = s (QuotientGroup.mk (s := C) g) := (inv_mul_eq_one.1 h1).symm
    rw [ite_eq_left hg, one_mul, retainedMinusGroupRingBasis_apply]
    change Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})
      (MonoidAlgebra.single g r) =
        Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})
          (r • MonoidAlgebra.single (Quotient.out (QuotientGroup.mk (s := C) g)) 1)
    rw [MonoidAlgebra.smul_single', mul_one]
    exact congrArg (fun x : G => Ideal.Quotient.mk
      (Ideal.span {MonoidAlgebra.single c (1 : O) + 1}) (MonoidAlgebra.single x r)) hg
  · have hg_eq : g = s (QuotientGroup.mk (s := C) g) * c := by
      calc g = s (QuotientGroup.mk (s := C) g) *
            ((s (QuotientGroup.mk (s := C) g))⁻¹ * g) := by
            rw [← mul_assoc, mul_inv_cancel, one_mul]
        _ = s (QuotientGroup.mk (s := C) g) * c := by rw [h2]
    have hg_ne : g ≠ s (QuotientGroup.mk (s := C) g) := fun h ↦ hc1 (by
      have h' : s (QuotientGroup.mk (s := C) g) * c =
          s (QuotientGroup.mk (s := C) g) * 1 :=
        hg_eq.symm.trans (h.trans (mul_one _).symm)
      exact mul_left_cancel h')
    have hcg : c * s (QuotientGroup.mk (s := C) g) = g := by
      rw [mul_comm, ← hg_eq]
    have hneg :
        Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})
            (MonoidAlgebra.single (s (QuotientGroup.mk (s := C) g)) (-r)) =
          Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})
            (MonoidAlgebra.single g r) := by
      rw [Ideal.Quotient.eq]
      have hdiff : MonoidAlgebra.single (s (QuotientGroup.mk (s := C) g)) (-r) -
          MonoidAlgebra.single g r =
          -(MonoidAlgebra.single c (1 : O) + 1) *
            MonoidAlgebra.single (s (QuotientGroup.mk (s := C) g)) r := by
        rw [neg_mul, add_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul, hcg,
          neg_add, MonoidAlgebra.single_neg, sub_eq_add_neg, add_comm]
      rw [hdiff]
      exact Ideal.mul_mem_right _ _ (Submodule.neg_mem _
        (Ideal.subset_span (Set.mem_singleton _)))
    rw [ite_eq_right hg_ne, retainedMinusGroupRingBasis_apply, neg_one_mul]
    change Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})
      (MonoidAlgebra.single g r) =
        Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})
          ((-r) • MonoidAlgebra.single (Quotient.out (QuotientGroup.mk (s := C) g)) 1)
    rw [MonoidAlgebra.smul_single', mul_one]
    exact hneg.symm

lemma minusGroupRingTrace_single_eq_zero_of_ne (O G : Type) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (g : G) (r : O)
    (hg : QuotientGroup.mk (s := Subgroup.zpowers c) g ≠ 1) :
    minusGroupRingTrace O G hc2 hc1
      (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})
        (MonoidAlgebra.single g r)) = 0 := by
  rw [minus_mk_single_eq_sign_smul_basis O G hc2 hc1 g r, map_smul,
    minusGroupRingTrace_basis O G hc2 hc1, if_neg hg, smul_zero]

lemma minusGroupRingTrace_mul_inv_self (O G : Type) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (q : G ⧸ Subgroup.zpowers c) :
    minusGroupRingTrace O G hc2 hc1
        (retainedMinusGroupRingBasis O G hc2 hc1 q⁻¹ *
          retainedMinusGroupRingBasis O G hc2 hc1 q) *
      minusGroupRingTrace O G hc2 hc1
        (retainedMinusGroupRingBasis O G hc2 hc1 q⁻¹ *
          retainedMinusGroupRingBasis O G hc2 hc1 q) = 1 := by
  classical
  let s : G ⧸ Subgroup.zpowers c → G := Quotient.out
  have hquot (x y : MonoidAlgebra O G) :
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1}) x *
        Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1}) y =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1}) (x * y) := rfl
  rw [retainedMinusGroupRingBasis_apply, retainedMinusGroupRingBasis_apply]
  simp_rw [hquot]
  rw [MonoidAlgebra.single_mul_single, one_mul,
    minus_mk_single_eq_sign_smul_basis O G hc2 hc1 (s q⁻¹ * s q) 1, map_smul]
  have hq : QuotientGroup.mk (s := Subgroup.zpowers c) (s q⁻¹ * s q) = 1 := by
    change (QuotientGroup.mk (s := Subgroup.zpowers c) (s q⁻¹) : G ⧸ Subgroup.zpowers c) *
      QuotientGroup.mk (s := Subgroup.zpowers c) (s q) = 1
    have hs (x : G ⧸ Subgroup.zpowers c) :
        QuotientGroup.mk (s := Subgroup.zpowers c) (s x) = x := Quotient.out_eq x
    rw [hs, hs, inv_mul_cancel]
  rw [minusGroupRingTrace_basis O G hc2 hc1, if_pos hq]
  simp only [smul_eq_mul, mul_one]
  split_ifs <;> norm_num

lemma minusGroupRingTrace_basis_mul_of_ne (O G : Type) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (i j : G ⧸ Subgroup.zpowers c)
    (hij : i * j ≠ 1) :
    minusGroupRingTrace O G hc2 hc1
      (retainedMinusGroupRingBasis O G hc2 hc1 i *
        retainedMinusGroupRingBasis O G hc2 hc1 j) = 0 := by
  classical
  let s : G ⧸ Subgroup.zpowers c → G := Quotient.out
  have hquot (x y : MonoidAlgebra O G) :
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1}) x *
        Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1}) y =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1}) (x * y) := rfl
  rw [retainedMinusGroupRingBasis_apply, retainedMinusGroupRingBasis_apply, hquot,
    MonoidAlgebra.single_mul_single, one_mul]
  apply minusGroupRingTrace_single_eq_zero_of_ne
  have hs (x : G ⧸ Subgroup.zpowers c) :
      QuotientGroup.mk (s := Subgroup.zpowers c) (s x) = x := Quotient.out_eq x
  intro h
  apply hij
  rw [← hs i, ← hs j]
  exact h

/-- The normalized inverse-coset dual family.  At the identity coset we use
`1` itself; this is necessary because the representative basis vector there
can instead be `-1`. -/
def minusGroupRingDual (O G : Type) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (q : G ⧸ Subgroup.zpowers c) :
    minusGroupRing O G c :=
  if q = 1 then 1 else
    minusGroupRingTrace O G hc2 hc1
        (retainedMinusGroupRingBasis O G hc2 hc1 q⁻¹ *
          retainedMinusGroupRingBasis O G hc2 hc1 q) •
      retainedMinusGroupRingBasis O G hc2 hc1 q⁻¹

lemma minusGroupRingTrace_dual_mul (O G : Type) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (i j : G ⧸ Subgroup.zpowers c) :
    minusGroupRingTrace O G hc2 hc1 (minusGroupRingDual O G hc2 hc1 i *
      retainedMinusGroupRingBasis O G hc2 hc1 j) = if i = j then 1 else 0 := by
  classical
  by_cases hi : i = 1
  · subst i
    rw [minusGroupRingDual, if_pos rfl, one_mul, minusGroupRingTrace_basis]
    simp only [eq_comm]
  · by_cases h : i = j
    · subst j
      rw [minusGroupRingDual, if_neg hi, smul_mul_assoc, map_smul, if_pos rfl,
        smul_eq_mul, minusGroupRingTrace_mul_inv_self]
    · rw [minusGroupRingDual, if_neg hi, smul_mul_assoc, map_smul, if_neg h, smul_eq_mul]
      have hzero : minusGroupRingTrace O G hc2 hc1
          (retainedMinusGroupRingBasis O G hc2 hc1 i⁻¹ *
            retainedMinusGroupRingBasis O G hc2 hc1 j) = 0 :=
        minusGroupRingTrace_basis_mul_of_ne O G hc2 hc1 i⁻¹ j (by
          intro heq
          apply h
          exact inv_mul_eq_one.1 heq)
      rw [hzero, mul_zero]

/-- The signed minus ring is a unit Frobenius algebra with no two-inversion
assumption. -/
def minusGroupRingUnitBasis (O G : Type) [CommRing O] [CommGroup G]
    [Fintype G] [DecidableEq G] {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) :
    UnitFrobeniusBasis O (minusGroupRing O G c) where
  κ := G ⧸ Subgroup.zpowers c
  fintypeκ := inferInstance
  decEqκ := inferInstance
  tr := minusGroupRingTrace O G hc2 hc1
  b := retainedMinusGroupRingBasis O G hc2 hc1
  dual := minusGroupRingDual O G hc2 hc1
  tr_mul_eq := minusGroupRingTrace_dual_mul O G hc2 hc1
  identityIndex := 1
  dual_identity := by simp [minusGroupRingDual]
  trace_basis := minusGroupRingTrace_basis O G hc2 hc1

/-- The actual signed/minus dual dictionary on the same coefficient ring,
including at the prime two. -/
def minusGroupRingDualCoinductionEquiv (O G : Type) [CommRing O] [CommGroup G]
    [Fintype G] [DecidableEq G] {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (M : Type) [AddCommGroup M] [Module O M] [Module (minusGroupRing O G c) M]
    [IsScalarTower O (minusGroupRing O G c) M] :
    (M →ₗ[minusGroupRing O G c] minusGroupRing O G c) ≃ₗ[O] (M →ₗ[O] O) :=
  UnitFrobeniusBasis.dualCoinductionEquiv (minusGroupRingUnitBasis O G hc2 hc1)

@[simp] lemma minusGroupRingDualCoinductionEquiv_apply (O G : Type) [CommRing O]
    [CommGroup G] [Fintype G] [DecidableEq G] {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (M : Type) [AddCommGroup M] [Module O M] [Module (minusGroupRing O G c) M]
    [IsScalarTower O (minusGroupRing O G c) M]
    (f : M →ₗ[minusGroupRing O G c] minusGroupRing O G c) (m : M) :
    minusGroupRingDualCoinductionEquiv O G hc2 hc1 M f m =
      minusGroupRingTrace O G hc2 hc1 (f m) := rfl

end DKSW.Lemma421.Coefficient

end
