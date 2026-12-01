/-
A nontrivial integral C2 control for `DKSW.QuotientLift`.

Let R = Z[C2].  We use the trivial-character action on the additive group Z.
For c the nonidentity group element, `(1+c)n = 2n`.  Hence Z/(1+c)Z is
Z/2Z, and 2 annihilates its nonzero generator while 2*1 = (1+c)*1 in the
full R-module.  This is exactly the lift that naive minus-ring action on the
full module would erase.  The abstract principal submodule in the control is
bottom; it is not a number-field ray-principal construction.
-/
import DKSWQuotientLift

noncomputable section

namespace DKSW.QuotientLift.C2Control

open DKSW.QuotientLift

abbrev C2 := ZMod 2
abbrev G := Multiplicative C2
abbrev R := MonoidAlgebra ℤ G

/-- The nonidentity element of C2, viewed in R. -/
def c : G := Multiplicative.ofAdd 1
def cR : R := MonoidAlgebra.single c 1

@[simp] lemma c_mul_self : c * c = 1 := by decide
@[simp] lemma c_ne_one : c ≠ 1 := by decide

@[simp] lemma cR_mul_self : cR * cR = 1 := by
  simp [cR, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]

/-- Trivial character, as a multiplicative hom into Z. -/
def trivialCharacter : G →* ℤ := 1

/-- Augmentation by the trivial character. -/
def trivialAugmentation : R →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ G trivialCharacter).toRingHom

/-- Sign character, used only to show that the minus-ring class of 2 is
nonzero: applying it to `1+cR` gives zero, while applying it to 2 gives 2. -/
def signCharacter : G →* ℤ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    fin_cases g <;> fin_cases h <;> decide

/-- Evaluation at the sign character. -/
def signAugmentation : R →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ G signCharacter).toRingHom

@[simp] lemma trivialAugmentation_cR : trivialAugmentation cR = 1 := by
  simp [trivialAugmentation, cR, trivialCharacter]

@[simp] lemma signAugmentation_cR : signAugmentation cR = -1 := by
  simp [signAugmentation, signCharacter, cR, c_ne_one]

@[simp] lemma signAugmentation_one_add_cR : signAugmentation (1 + cR) = 0 := by
  simp

/-- The full integral group-ring action on Z induced by the trivial
character.  It is deliberately an action of R, not of R/(1+cR). -/
local instance moduleInt : Module R ℤ := Module.compHom ℤ trivialAugmentation

lemma trivial_smul (r : R) (n : ℤ) : r • n = trivialAugmentation r * n := rfl

@[simp] lemma cR_smul_int (n : ℤ) : cR • n = n := by
  rw [trivial_smul, trivialAugmentation_cR, one_mul]

@[simp] lemma one_add_cR_smul_int (n : ℤ) : (1 + cR) • n = 2 * n := by
  rw [add_smul, one_smul, cR_smul_int]
  ring

@[simp] lemma two_smul_int (n : ℤ) : (2 : R) • n = 2 * n := by
  change trivialAugmentation 2 * n = 2 * n
  rw [map_ofNat]

/-- In this full module the coefficient 2 certainly does not annihilate 1. -/
lemma full_two_smul_one_ne_zero : (2 : R) • (1 : ℤ) ≠ 0 := by
  simp

/-- A genuine nonzero full-ring correction witness. -/
lemma concrete_h10 :
    (2 : R) • (1 : ℤ) = 0 + (1 + cR) • (1 : ℤ) := by
  simp

/-- The correction submodule does not contain 1, so its quotient generator
is nonzero. -/
lemma generator_not_mem_correction : (1 : ℤ) ∉ correction (R := R) (N := ℤ) cR := by
  rw [correction, LinearMap.mem_range]
  rintro ⟨a, ha⟩
  simp only [LinearMap.lsmul_apply, one_add_cR_smul_int] at ha
  omega

lemma minus_generator_ne_zero :
    (Submodule.Quotient.mk (1 : ℤ) : ℤ ⧸ correction (R := R) (N := ℤ) cR) ≠ 0 := by
  simpa only [ne_eq, Submodule.Quotient.mk_eq_zero] using generator_not_mem_correction

/-- The coefficient 2 is not zero in the actual integral minus quotient.
If it were, membership in the principal ideal `(1+cR)` and sign evaluation
would give `2=0` in Z. -/
lemma minus_two_ne_zero : Ideal.Quotient.mk (minusIdeal cR) (2 : R) ≠ 0 := by
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  rintro ⟨a, ha⟩
  have heval := congrArg signAugmentation ha
  simp only [map_mul, signAugmentation_one_add_cR, mul_zero, map_ofNat] at heval
  norm_num at heval

-- The same induced quotient action as in the generic interface.
local instance controlSMul : SMul (MinusRing cR) (ℤ ⧸ correction (R := R) (N := ℤ) cR) :=
  (correction_torsionSet cR).hasSMul

local instance controlModule : Module (MinusRing cR) (ℤ ⧸ correction (R := R) (N := ℤ) cR) :=
  (correction_torsionSet cR).module

/-- Nonzero scalar, nonzero quotient generator, and annihilation: this is a
nondegenerate (9)-shaped control rather than `0 • 0 = 0`. -/
lemma concrete_h9 :
    (Ideal.Quotient.mk (minusIdeal cR) (2 : R)) •
      (Submodule.Quotient.mk (1 : ℤ) : ℤ ⧸ correction (R := R) (N := ℤ) cR) = 0 := by
  apply (minus_annihilation_iff cR 2 1).mpr
  exact ⟨1, by simp⟩

/-- The generic exact-lift theorem recovers an honest witness, while the
explicit witness above is definitionally the useful one `a=1`. -/
lemma generic_lift_exists :
    ∃ a : ℤ, (2 : R) • (1 : ℤ) = (1 + cR) • a :=
  (minus_annihilation_iff cR 2 1).mp concrete_h9

/-- Negative control: the minus quotient cannot act on the original Z in a
way compatible with the full-ring action.  Indeed `1+cR` is zero in the
coefficient quotient but acts as multiplication by 2 on `1 : Z`. -/
lemma no_compatible_minus_action_on_int (m : Module (MinusRing cR) ℤ)
    (compat : ∀ (r : R) (n : ℤ),
      letI := m
      Ideal.Quotient.mk (minusIdeal cR) r • n = r • n) : False := by
  letI := m
  have hq : Ideal.Quotient.mk (minusIdeal cR) (1 + cR) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (1 + cR))
  have h := compat (1 + cR) 1
  rw [hq, zero_smul, one_add_cR_smul_int] at h
  norm_num at h

/-- Applying 1-cR to the concrete (10) shape kills the correction, as the
retained integral p9 theorem predicts.  In the trivial-character module the
resulting action on rays is zero; no field unit is inferred. -/
lemma concrete_p9 (z a : ℤ)
    (h10 : (2 : R) • (1 : ℤ) = z + (1 + cR) • a) :
    ((1 - cR) * 2) • (1 : ℤ) = (1 - cR) • z :=
  DKSW.P9.Audit.p9_main_integral cR_mul_self rfl 1 z a h10

/-- Also instantiate the two-stage class quotient, with the explicitly
abstract choice `P=bot`.  This checks the complete generic (9)->(10)->(11)
interface, but is not a ray-class construction. -/
local instance bottomClassSMul :
    SMul (MinusRing cR) (MinusClass cR (⊥ : Submodule R ℤ)) :=
  (correction_torsionSet (N := ClassModule (⊥ : Submodule R ℤ)) cR).hasSMul

local instance bottomClassModule :
    Module (MinusRing cR) (MinusClass cR (⊥ : Submodule R ℤ)) :=
  (correction_torsionSet (N := ClassModule (⊥ : Submodule R ℤ)) cR).module

lemma concrete_class_h9 :
    (Ideal.Quotient.mk (minusIdeal cR) (2 : R)) •
      (Submodule.Quotient.mk
        (Submodule.Quotient.mk (1 : ℤ) : ClassModule (⊥ : Submodule R ℤ)) :
        MinusClass cR (⊥ : Submodule R ℤ)) = 0 := by
  exact minus_annihilation_of_principal_correction cR (⊥ : Submodule R ℤ)
    2 1 0 1 (Submodule.zero_mem _) concrete_h10

lemma concrete_class_p9_witnesses :
    ∃ z : ℤ, z ∈ (⊥ : Submodule R ℤ) ∧ ∃ a : ℤ,
      (2 : R) • (1 : ℤ) = z + (1 + cR) • a ∧
      ((1 - cR) * 2) • (1 : ℤ) = (1 - cR) • z ∧
      ((1 - cR) * 2) • (1 : ℤ) ∈ (⊥ : Submodule R ℤ) :=
  p9_integral_of_minus_annihilation cR (⊥ : Submodule R ℤ)
    cR_mul_self rfl 1 concrete_class_h9

#print axioms DKSW.QuotientLift.C2Control.full_two_smul_one_ne_zero
#print axioms DKSW.QuotientLift.C2Control.concrete_h10
#print axioms DKSW.QuotientLift.C2Control.minus_generator_ne_zero
#print axioms DKSW.QuotientLift.C2Control.minus_two_ne_zero
#print axioms DKSW.QuotientLift.C2Control.concrete_h9
#print axioms DKSW.QuotientLift.C2Control.no_compatible_minus_action_on_int
#print axioms DKSW.QuotientLift.C2Control.concrete_p9
#print axioms DKSW.QuotientLift.C2Control.concrete_class_h9
#print axioms DKSW.QuotientLift.C2Control.concrete_class_p9_witnesses

end DKSW.QuotientLift.C2Control
