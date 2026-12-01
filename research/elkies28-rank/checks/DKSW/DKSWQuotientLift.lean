/-
DKSW arXiv:2310.16399v1, pp.8--9: the integral quotient/lift step
from annihilation in a minus ray-class quotient to equation (10).

This file imports and uses the retained `DKSWP9Audit`; it does not restate
`p9_main_integral`.  All groups are additive.  There are two distinct
quotients: `M / P` (an abstract ideal-group modulo ray-principal ideals),
then its quotient by the image of `1+c`.  No number field or ray-class
congruence is manufactured here.
-/
import DKSWP9Audit

noncomputable section

namespace DKSW.QuotientLift

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The ideal whose quotient is the integral minus coefficient ring. -/
abbrev minusIdeal (c : R) : Ideal R := Ideal.span {1 + c}

/-- The integral minus coefficient ring. -/
abbrev MinusRing (c : R) := R ⧸ minusIdeal c

/-- The correction submodule `(1+c)N`, with its elements presented by lifts. -/
def correction {N : Type*} [AddCommGroup N] [Module R N] (c : R) :
    Submodule R N := LinearMap.range (LinearMap.lsmul R N (1 + c))

/-- An abstract ideal/class quotient, before taking its minus part. -/
abbrev ClassModule (P : Submodule R M) := M ⧸ P

/-- The minus quotient of an abstract class group. -/
abbrev MinusClass (c : R) (P : Submodule R M) :=
  (ClassModule P) ⧸ correction (R := R) (N := ClassModule P) c

lemma correction_isTorsionBy {N : Type*} [AddCommGroup N] [Module R N]
    (c : R) : Module.IsTorsionBy R (N ⧸ correction (R := R) (N := N) c) (1 + c) := by
  rw [Module.isTorsionBy_quotient_iff]
  intro x
  exact LinearMap.mem_range.mpr ⟨x, rfl⟩

lemma correction_torsionSet {N : Type*} [AddCommGroup N] [Module R N] (c : R) :
    Module.IsTorsionBySet R (N ⧸ correction (R := R) (N := N) c) (minusIdeal c) :=
  (Module.isTorsionBySet_span_singleton_iff (M := N ⧸ correction (R := R) (N := N) c)
    (1 + c)).mpr (correction_isTorsionBy c)

section QuotientAction

variable (c : R)

local instance correctionSMul {N : Type*} [AddCommGroup N] [Module R N] :
    SMul (MinusRing c) (N ⧸ correction (R := R) (N := N) c) :=
  (correction_torsionSet c).hasSMul

local instance correctionModule {N : Type*} [AddCommGroup N] [Module R N] :
    Module (MinusRing c) (N ⧸ correction (R := R) (N := N) c) :=
  (correction_torsionSet c).module

/-- The induced quotient-ring action is computed by any integral lift. -/
@[simp] lemma quotient_mk_smul {N : Type*} [AddCommGroup N] [Module R N]
    (r : R) (x : N) :
    (Ideal.Quotient.mk (minusIdeal c) r) •
        (Submodule.Quotient.mk x : N ⧸ correction (R := R) (N := N) c) =
      Submodule.Quotient.mk (r • x) := by
  rw [Module.IsTorsionBySet.mk_smul, Submodule.Quotient.mk_smul]

/-- Exact lift criterion.  Annihilation after both scalar and module
quotients is equivalent to a genuine full-ring equation with a lift `a`.
No hypothesis that the minus ring acts on `N` itself is present. -/
theorem minus_annihilation_iff {N : Type*} [AddCommGroup N] [Module R N]
    (δ : R) (x : N) :
    (Ideal.Quotient.mk (minusIdeal c) δ) •
        (Submodule.Quotient.mk x : N ⧸ correction (R := R) (N := N) c) = 0 ↔
      ∃ a : N, δ • x = (1 + c) • a := by
  rw [quotient_mk_smul, Submodule.Quotient.mk_eq_zero]
  change δ • x ∈ LinearMap.range (LinearMap.lsmul R N (1 + c)) ↔ _
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by simpa only [LinearMap.lsmul_apply] using ha.symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by simpa only [LinearMap.lsmul_apply] using ha.symm⟩

end QuotientAction

section ClassLift

variable (c : R) (P : Submodule R M)

local instance classCorrectionSMul : SMul (MinusRing c) (MinusClass c P) :=
  (correction_torsionSet c).hasSMul

local instance classCorrectionModule : Module (MinusRing c) (MinusClass c P) :=
  (correction_torsionSet c).module

/-- `(9)` gives the exact ideal-level form `(10)`: after choosing a lift
of the correction class, equality in `M/P` supplies a genuine element `z`
of the specified ray-principal submodule `P`. -/
theorem exists_principal_correction_of_minus_annihilation
    (δ : R) (x : M)
    (h9 : (Ideal.Quotient.mk (minusIdeal c) δ) •
      (Submodule.Quotient.mk (Submodule.Quotient.mk x : ClassModule P) :
        MinusClass c P) = 0) :
    ∃ z : M, z ∈ P ∧ ∃ a : M, δ • x = z + (1 + c) • a := by
  obtain ⟨b, hb⟩ := (minus_annihilation_iff c δ
    (Submodule.Quotient.mk x : ClassModule P)).mp h9
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective P b
  subst b
  have hquot :
      (Submodule.Quotient.mk (δ • x) : ClassModule P) =
        Submodule.Quotient.mk ((1 + c) • a) := by
    simpa only [← Submodule.Quotient.mk_smul] using hb
  let z := δ • x - (1 + c) • a
  refine ⟨z, (Submodule.Quotient.eq P).mp hquot, a, ?_⟩
  dsimp [z]
  abel

/-- Conversely, any full ideal-group relation of shape `(10)` descends to
minus-quotient annihilation after passing to the class group. -/
theorem minus_annihilation_of_principal_correction
    (δ : R) (x z a : M) (hz : z ∈ P)
    (h10 : δ • x = z + (1 + c) • a) :
    (Ideal.Quotient.mk (minusIdeal c) δ) •
      (Submodule.Quotient.mk (Submodule.Quotient.mk x : ClassModule P) :
        MinusClass c P) = 0 := by
  apply (minus_annihilation_iff c δ (Submodule.Quotient.mk x : ClassModule P)).mpr
  refine ⟨Submodule.Quotient.mk a, ?_⟩
  simp only [← Submodule.Quotient.mk_smul]
  apply (Submodule.Quotient.eq P).mpr
  rw [h10]
  simpa using hz

/-- Compose the exact quotient/lift theorem with the retained integral
`(10) => (11)` result.  The conclusion remains an equation in the full
`R`-module, and its right side lies in the declared principal submodule. -/
theorem p9_integral_of_minus_annihilation
    {δ ε : R} (hc : c * c = 1) (hδε : (1 - c) * δ = ε) (x : M)
    (h9 : (Ideal.Quotient.mk (minusIdeal c) δ) •
      (Submodule.Quotient.mk (Submodule.Quotient.mk x : ClassModule P) :
        MinusClass c P) = 0) :
    ∃ z : M, z ∈ P ∧ ∃ a : M,
      δ • x = z + (1 + c) • a ∧ ε • x = (1 - c) • z ∧ ε • x ∈ P := by
  obtain ⟨z, hz, a, h10⟩ :=
    exists_principal_correction_of_minus_annihilation c P δ x h9
  have h11 : ε • x = (1 - c) • z :=
    DKSW.P9.Audit.p9_main_integral hc hδε x z a h10
  refine ⟨z, hz, a, h10, h11, ?_⟩
  rw [h11]
  exact P.smul_mem (1 - c) hz

end ClassLift

/-- In the quotient coefficient ring, complex conjugation is `-1`. -/
@[simp] theorem quotient_c (c : R) :
    Ideal.Quotient.mk (minusIdeal c) c = -1 := by
  have h : Ideal.Quotient.mk (minusIdeal c) (1 + c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (1 + c))
  rw [map_add, map_one] at h
  linear_combination h

@[simp] theorem quotient_one_sub_c (c : R) :
    Ideal.Quotient.mk (minusIdeal c) (1 - c) = 2 := by
  rw [map_sub, map_one, quotient_c]
  ring

/-- The exponent halving identity is asserted only after mapping to the
minus ring, never as a full-ring identity on ideal classes. -/
theorem quotient_one_sub_mul (c δ : R) :
    Ideal.Quotient.mk (minusIdeal c) ((1 - c) * δ) =
      2 * Ideal.Quotient.mk (minusIdeal c) δ := by
  rw [map_mul, quotient_one_sub_c]

#print axioms DKSW.QuotientLift.correction_isTorsionBy
#print axioms DKSW.QuotientLift.minus_annihilation_iff
#print axioms DKSW.QuotientLift.exists_principal_correction_of_minus_annihilation
#print axioms DKSW.QuotientLift.minus_annihilation_of_principal_correction
#print axioms DKSW.QuotientLift.p9_integral_of_minus_annihilation
#print axioms DKSW.QuotientLift.quotient_one_sub_mul

end DKSW.QuotientLift
