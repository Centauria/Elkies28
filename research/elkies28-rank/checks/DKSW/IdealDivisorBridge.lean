import RayClassObjectInterface
import DKSWPrincipalDivisor
import DKSWQuotientLift

/-!
# Nonzero fractional ideals as signed divisors

This is the missing direct multiplicative-ideal interface for DKSW (10).
`FractionalIdeal.count` supplies signed integral exponents; no positivity or
integrality assumption is made.  The source `DivisorRayClass` is not changed.
-/

noncomputable section

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace DKSW.IdealDivisorBridge

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The signed divisor of a nonzero fractional ideal. -/
noncomputable def idealDivisor :
    Additive (FractionalIdeal R⁰ K)ˣ →+ (HeightOneSpectrum R →₀ ℤ) where
  toFun I := Finsupp.ofSupportFinite
    (fun v ↦ FractionalIdeal.count K v (I.toMul : FractionalIdeal R⁰ K))
    (FractionalIdeal.finite_factors _)
  map_zero' := by
    ext v
    exact FractionalIdeal.count_one K v
  map_add' I J := by
    ext v
    simp only [Finsupp.add_apply]
    change FractionalIdeal.count K v ((I.toMul * J.toMul : (FractionalIdeal R⁰ K)ˣ) :
      FractionalIdeal R⁰ K) = _
    rw [Units.val_mul, FractionalIdeal.count_mul K v I.toMul.ne_zero J.toMul.ne_zero]
    rfl

@[simp] lemma idealDivisor_apply (I : Additive (FractionalIdeal R⁰ K)ˣ)
    (v : HeightOneSpectrum R) :
    idealDivisor I v = FractionalIdeal.count K v (I.toMul : FractionalIdeal R⁰ K) := rfl

lemma idealDivisor_injective : Function.Injective (idealDivisor (R := R) (K := K)) := by
  intro I J hIJ
  apply Units.ext
  have hc : ∀ v : HeightOneSpectrum R,
      FractionalIdeal.count K v (I.toMul : FractionalIdeal R⁰ K) =
        FractionalIdeal.count K v (J.toMul : FractionalIdeal R⁰ K) := by
    intro v
    exact congrArg (fun d : HeightOneSpectrum R →₀ ℤ ↦ d v) hIJ
  calc
    (I.toMul : FractionalIdeal R⁰ K) =
        ∏ᶠ v : HeightOneSpectrum R,
          (v.asIdeal : FractionalIdeal R⁰ K) ^
            FractionalIdeal.count K v (I.toMul : FractionalIdeal R⁰ K) :=
      (FractionalIdeal.finprod_heightOneSpectrum_factorization' K I.toMul.ne_zero).symm
    _ = ∏ᶠ v : HeightOneSpectrum R,
          (v.asIdeal : FractionalIdeal R⁰ K) ^
            FractionalIdeal.count K v (J.toMul : FractionalIdeal R⁰ K) := by
      apply finprod_congr
      intro v
      rw [hc v]
    _ = (J.toMul : FractionalIdeal R⁰ K) :=
      FractionalIdeal.finprod_heightOneSpectrum_factorization' K J.toMul.ne_zero

lemma idealDivisor_surjective : Function.Surjective (idealDivisor (R := R) (K := K)) := by
  classical
  intro d
  have hd0 : d.prod (fun v n ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ n) ≠ 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦
      zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  refine ⟨Additive.ofMul (Units.mk0
    (d.prod (fun v n ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ n)) hd0), ?_⟩
  ext v
  exact FractionalIdeal.count_finsuppProd K v d

/-- Nonzero fractional ideals are canonically the free abelian group of signed divisors. -/
noncomputable def idealDivisorEquiv :
    Additive (FractionalIdeal R⁰ K)ˣ ≃+ (HeightOneSpectrum R →₀ ℤ) :=
  AddEquiv.ofBijective idealDivisor ⟨idealDivisor_injective, idealDivisor_surjective⟩

/-- Nonzero fractional ideals coprime to `T`, expressed by zero signed count at every place of `T`. -/
def fractionalIdealsOff (T : Set (HeightOneSpectrum R)) :
    AddSubgroup (Additive (FractionalIdeal R⁰ K)ˣ) where
  carrier := {I | ∀ v ∈ T, FractionalIdeal.count K v (I.toMul : FractionalIdeal R⁰ K) = 0}
  zero_mem' := by
    intro v _
    exact FractionalIdeal.count_one K v
  add_mem' {I J} hI hJ := by
    intro v hv
    change FractionalIdeal.count K v ((I.toMul * J.toMul : (FractionalIdeal R⁰ K)ˣ) :
      FractionalIdeal R⁰ K) = 0
    rw [Units.val_mul, FractionalIdeal.count_mul K v I.toMul.ne_zero J.toMul.ne_zero,
      hI v hv, hJ v hv, add_zero]
  neg_mem' {I} hI := by
    intro v hv
    change FractionalIdeal.count K v ((I.toMul⁻¹ : (FractionalIdeal R⁰ K)ˣ) :
      FractionalIdeal R⁰ K) = 0
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hI v hv, neg_zero]

variable (H : Type*) [Field H] [NumberField H]
  (T : Set (HeightOneSpectrum (𝓞 H)))

/-- The signed-divisor map, with source and target both restricted to ideals/divisors prime to `T`. -/
noncomputable def idealDivisorOff :
    fractionalIdealsOff (R := 𝓞 H) (K := H) T →+ New.BrumerStark.divisorsOff H T where
  toFun I := ⟨idealDivisor I.1, I.2⟩
  map_zero' := Subtype.ext (map_zero idealDivisor)
  map_add' I J := Subtype.ext (map_add idealDivisor I.1 J.1)

lemma idealDivisorOff_surjective : Function.Surjective (idealDivisorOff H T) := by
  intro d
  obtain ⟨I, hI⟩ := idealDivisor_surjective (R := 𝓞 H) (K := H) (d : _ →₀ ℤ)
  have hIT : I ∈ fractionalIdealsOff (R := 𝓞 H) (K := H) T := by
    intro v hv
    change idealDivisor I v = 0
    rw [hI]
    exact d.property v hv
  refine ⟨⟨I, hIT⟩, ?_⟩
  exact Subtype.ext hI

/-- The canonical equivalence between multiplicative fractional ideals prime to `T` and
`New.BrumerStark.divisorsOff H T`.  Addition on the left is multiplication of ideals. -/
noncomputable def idealDivisorOffEquiv :
    fractionalIdealsOff (R := 𝓞 H) (K := H) T ≃+ New.BrumerStark.divisorsOff H T :=
  AddEquiv.ofBijective (idealDivisorOff H T)
    ⟨fun _ _ h ↦ Subtype.ext (idealDivisor_injective (congrArg Subtype.val h)),
      idealDivisorOff_surjective H T⟩

/-- Compatibility of the source `ordAt` with the `-log` normalization used by R6. -/
lemma brumerStark_ordAt_eq_neg_log (w : HeightOneSpectrum (𝓞 H)) (x : Hˣ) :
    New.BrumerStark.ordAt H w (Additive.ofMul x) = -(w.valuation H (x : H)).log := by
  change -Multiplicative.toAdd (w.valuationOfNeZero x) = _
  congr 1
  have hval : w.valuation H (x : H) =
      WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero x)) := by
    rw [← w.valuationOfNeZero_eq x]
    exact congrArg WithZero.coe (ofAdd_toAdd (w.valuationOfNeZero x)).symm
  rw [hval, WithZero.log_exp]

/-- The canonical nonzero fractional ideal generated by a field unit. -/
noncomputable def principalIdealUnit (x : Hˣ) : (FractionalIdeal (𝓞 H)⁰ H)ˣ :=
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 H)⁰ (x : H))
    (FractionalIdeal.spanSingleton_ne_zero_iff.2 x.ne_zero)

/-- A smooth unit generates a fractional ideal coprime to `T`. -/
noncomputable def principalIdealOff (x : New.BrumerStark.smoothUnits H T) :
    fractionalIdealsOff (R := 𝓞 H) (K := H) T :=
  ⟨Additive.ofMul (principalIdealUnit H (x : Hˣ)), by
    intro w hw
    change FractionalIdeal.count H w
      (FractionalIdeal.spanSingleton (𝓞 H)⁰ ((x : Hˣ) : H)) = 0
    rw [← DKSW.PrincipalDivisor.neg_log_valuation_eq_count w (x : Hˣ).ne_zero,
      ← brumerStark_ordAt_eq_neg_log H w (x : Hˣ)]
    exact New.BrumerStark.ordAt_eq_zero_of_mem x hw⟩

/-- Under the ideal/divisor equivalence, a canonical principal generator has exactly the
source's principal divisor.  The exponents may be positive or negative. -/
theorem idealDivisorOff_principalIdealOff (x : New.BrumerStark.smoothUnits H T) :
    idealDivisorOff H T (principalIdealOff H T x) =
      New.BrumerStark.divD H T (Additive.ofMul x) := by
  apply Subtype.ext
  ext w
  change FractionalIdeal.count H w
      (FractionalIdeal.spanSingleton (𝓞 H)⁰ ((x : Hˣ) : H)) =
    New.BrumerStark.ordAt H w (Additive.ofMul (x : Hˣ))
  exact (DKSW.PrincipalDivisor.neg_log_valuation_eq_count w (x : Hˣ).ne_zero).symm.trans
    (brumerStark_ordAt_eq_neg_log H w (x : Hˣ)).symm

/-- R4's principal subgroup on the actual ideal side: the pullback of the unchanged source
`principalDivisors` along the canonical equivalence. -/
def principalIdealDivisors : AddSubgroup (fractionalIdealsOff (R := 𝓞 H) (K := H) T) :=
  (New.BrumerStark.principalDivisors H T).comap (idealDivisorOff H T)

/-- Membership in the principal ideal-side kernel is exactly the range of the canonical
smooth-unit principal generators. -/
theorem mem_principalIdealDivisors_iff {I : fractionalIdealsOff (R := 𝓞 H) (K := H) T} :
    I ∈ principalIdealDivisors H T ↔ ∃ x : New.BrumerStark.smoothUnits H T,
      principalIdealOff H T x = I := by
  constructor
  · intro hI
    change idealDivisorOff H T I ∈ New.BrumerStark.principalDivisors H T at hI
    obtain ⟨x, hx⟩ := hI
    refine ⟨Additive.toMul x, ?_⟩
    apply (idealDivisorOffEquiv H T).injective
    change idealDivisorOff H T (principalIdealOff H T (Additive.toMul x)) =
      idealDivisorOff H T I
    rw [idealDivisorOff_principalIdealOff]
    exact hx
  · rintro ⟨x, rfl⟩
    change idealDivisorOff H T (principalIdealOff H T x) ∈
      New.BrumerStark.principalDivisors H T
    rw [idealDivisorOff_principalIdealOff]
    exact ⟨Additive.ofMul x, rfl⟩

/-- The surjection from actual multiplicative ideals prime to `T` to the unchanged R5
`DivisorRayClass`. -/
noncomputable def fractionalIdealClass :
    fractionalIdealsOff (R := 𝓞 H) (K := H) T →+
      DKSW.RayClassObject.DivisorRayClass H T :=
  (DKSW.RayClassObject.divisorClass H T).comp (idealDivisorOff H T)

theorem fractionalIdealClass_surjective : Function.Surjective (fractionalIdealClass H T) := by
  intro c
  obtain ⟨d, rfl⟩ := DKSW.RayClassObject.divisorClass_surjective H T c
  obtain ⟨I, rfl⟩ := idealDivisorOff_surjective H T d
  exact ⟨I, rfl⟩

/-- Exact kernel of the ideal-to-ray-class surjection. -/
theorem fractionalIdealClass_eq_zero_iff {I : fractionalIdealsOff (R := 𝓞 H) (K := H) T} :
    fractionalIdealClass H T I = 0 ↔ I ∈ principalIdealDivisors H T := by
  change DKSW.RayClassObject.divisorClass H T (idealDivisorOff H T I) = 0 ↔
    idealDivisorOff H T I ∈ New.BrumerStark.principalDivisors H T
  exact DKSW.RayClassObject.divisorClass_eq_zero_iff H T

/-- A zero ideal class has a canonical smooth-unit principal generator on the ideal side. -/
theorem zero_class_principalIdealOff {I : fractionalIdealsOff (R := 𝓞 H) (K := H) T}
    (hI : fractionalIdealClass H T I = 0) :
    ∃ x : New.BrumerStark.smoothUnits H T, principalIdealOff H T x = I :=
  mem_principalIdealDivisors_iff H T |>.1 ((fractionalIdealClass_eq_zero_iff H T).1 hI)

theorem fractionalIdealClass_eq_iff_sub_mem
    {I J : fractionalIdealsOff (R := 𝓞 H) (K := H) T} :
    fractionalIdealClass H T I = fractionalIdealClass H T J ↔
      I - J ∈ principalIdealDivisors H T := by
  rw [← sub_eq_zero, ← map_sub, fractionalIdealClass_eq_zero_iff]

/-- Exact submodule descriptor for R4.  Here `M` is `fractionalIdealsOff H T` and this is its
range-principal `P`.  Stability under the declared ring action is an explicit premise; this
definition does not construct a Galois action or assume DKSW annihilation. -/
def principalSubmoduleOfStable (A : Type*) [CommRing A]
    [Module A (fractionalIdealsOff (R := 𝓞 H) (K := H) T)]
    (hP : ∀ (r : A) {I : fractionalIdealsOff (R := 𝓞 H) (K := H) T},
      I ∈ principalIdealDivisors H T → r • I ∈ principalIdealDivisors H T) :
    Submodule A (fractionalIdealsOff (R := 𝓞 H) (K := H) T) where
  carrier := principalIdealDivisors H T
  zero_mem' := (principalIdealDivisors H T).zero_mem
  add_mem' := (principalIdealDivisors H T).add_mem
  smul_mem' := hP

section R4Composition

variable (A : Type*) [CommRing A]
  [Module A (fractionalIdealsOff (R := 𝓞 H) (K := H) T)]
  (hP : ∀ (r : A) {I : fractionalIdealsOff (R := 𝓞 H) (K := H) T},
    I ∈ principalIdealDivisors H T → r • I ∈ principalIdealDivisors H T)
  (c : A)

local instance principalCorrectionSMul :
    SMul (DKSW.QuotientLift.MinusRing c)
      (DKSW.QuotientLift.MinusClass c (principalSubmoduleOfStable H T A hP)) :=
  (DKSW.QuotientLift.correction_torsionSet
    (N := DKSW.QuotientLift.ClassModule (principalSubmoduleOfStable H T A hP)) c).hasSMul

local instance principalCorrectionModule :
    Module (DKSW.QuotientLift.MinusRing c)
      (DKSW.QuotientLift.MinusClass c (principalSubmoduleOfStable H T A hP)) :=
  (DKSW.QuotientLift.correction_torsionSet
    (N := DKSW.QuotientLift.ClassModule (principalSubmoduleOfStable H T A hP)) c).module

/-- The exact R4/R5 composition on multiplicative ideals.  The hypothesis is annihilation in
R4's two-stage quotient, not DKSW Theorem 2.4.  The conclusion has an actual smooth field-unit
generator `(z)` of the principal correction. -/
theorem exists_smooth_principal_correction_of_minus_annihilation
    (δ : A) (x : fractionalIdealsOff (R := 𝓞 H) (K := H) T)
    (h9 : (Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
      (Submodule.Quotient.mk
        (Submodule.Quotient.mk x :
          DKSW.QuotientLift.ClassModule (principalSubmoduleOfStable H T A hP)) :
        DKSW.QuotientLift.MinusClass c (principalSubmoduleOfStable H T A hP)) = 0) :
    ∃ z : New.BrumerStark.smoothUnits H T,
      ∃ a : fractionalIdealsOff (R := 𝓞 H) (K := H) T,
        δ • x = (principalIdealOff H T z :
          fractionalIdealsOff (R := 𝓞 H) (K := H) T) + (1 + c) • a := by
  obtain ⟨w, hw, a, h10⟩ :=
    DKSW.QuotientLift.exists_principal_correction_of_minus_annihilation c
      (principalSubmoduleOfStable H T A hP) δ x h9
  change w ∈ principalIdealDivisors H T at hw
  obtain ⟨z, hz⟩ := (mem_principalIdealDivisors_iff H T).1 hw
  refine ⟨z, a, ?_⟩
  rw [hz]
  exact h10

end R4Composition

#print axioms DKSW.IdealDivisorBridge.idealDivisor_injective
#print axioms DKSW.IdealDivisorBridge.idealDivisor_surjective
#print axioms DKSW.IdealDivisorBridge.idealDivisorOffEquiv
#print axioms DKSW.IdealDivisorBridge.idealDivisorOff_principalIdealOff
#print axioms DKSW.IdealDivisorBridge.mem_principalIdealDivisors_iff
#print axioms DKSW.IdealDivisorBridge.fractionalIdealClass_surjective
#print axioms DKSW.IdealDivisorBridge.fractionalIdealClass_eq_zero_iff
#print axioms DKSW.IdealDivisorBridge.zero_class_principalIdealOff
#print axioms DKSW.IdealDivisorBridge.fractionalIdealClass_eq_iff_sub_mem
#print axioms DKSW.IdealDivisorBridge.exists_smooth_principal_correction_of_minus_annihilation

end DKSW.IdealDivisorBridge
