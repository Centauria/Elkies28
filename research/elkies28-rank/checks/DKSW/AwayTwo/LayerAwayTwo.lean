import AwayTwoFitting
import New.Congruences.FirstOrder.RibetLayerMinus
import Mathlib.RingTheory.TensorProduct.Finite

/-! # The away-from-two relation on the actual full ray-class layer -/
noncomputable section

open NumberField New New.OddPart New.OddPart.SelmerLayer New.BrumerStark
open New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct

namespace DKSW.AwayTwo.Layer


variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]

attribute [local instance] layerBaseAlgebra ribetLayerCommGroup

local notation "F" => maximalRealSubfield E
local notation "H" => layerField ℓ E b
local notation "G" => RibetLayerGroup ℓ E b
local notation "c" => layerConjugation ℓ E b

/-- DK's full ray class group `Clᵀ(H)`, with empty finite splitting set. -/
abbrev DKRayClass (q : FinPlace F) :=
  divisorsOff H (layerPlacesAbove ℓ E b q) ⧸
    principalDivisors H (layerPlacesAbove ℓ E b q)
local notation "K" => Localization.Away (2 : ℤ)
local instance : Fintype G := Fintype.ofFinite G

private theorem smoothingStableFull (q : FinPlace F) (g : G) :
    ∀ w, w ∈ layerPlacesAbove ℓ E b q ↔
      w.comap g.toRingEquiv.toRingHom ∈ layerPlacesAbove ℓ E b q := by
  obtain ⟨a, ε, rfl⟩ := exists_layerAction b g
  exact layerPlacesAbove_stable_twist b a ε q

private abbrev fullRayAut (q : FinPlace F) (g : G) :=
  brumerStarkRayClassAut g.toRingEquiv (smoothingStableFull q g)

private theorem fullRayAut_one (q : FinPlace F) (x : DKRayClass (ℓ := ℓ) (b := b) q) :
    fullRayAut q (1 : G) x = x := by
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change fullRayAut q (1 : G) (QuotientAddGroup.mk d) = QuotientAddGroup.mk d
  rw [fullRayAut, brumerStarkRayClassAut_mk]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  have he : (1 : G).toRingEquiv = (1 : H ≃+* H) := RingEquiv.ext fun _ ↦ rfl
  change divAct (1 : G).toRingEquiv d.val w = d.val w
  rw [he]
  simpa only [primeAct_one] using divAct_apply (1 : H ≃+* H) d.val w

private theorem fullRayAut_mul (q : FinPlace F) (g h : G)
    (x : DKRayClass (ℓ := ℓ) (b := b) q) :
    fullRayAut q (g * h) x = fullRayAut q g (fullRayAut q h x) := by
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change fullRayAut q (g * h) (QuotientAddGroup.mk d) =
    fullRayAut q g (fullRayAut q h (QuotientAddGroup.mk d))
  simp only [fullRayAut, brumerStarkRayClassAut_mk]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  obtain ⟨v, rfl⟩ := (primeAct (g.toRingEquiv * h.toRingEquiv)).surjective w
  change divAct (g.toRingEquiv * h.toRingEquiv) d.val _ =
    divAct g.toRingEquiv (divAct h.toRingEquiv d.val) _
  rw [divAct_apply, primeAct_mul, divAct_apply, divAct_apply]

/-- The genuine integral action on the full divisor ray-class group. -/
def fullRayClassRepresentation (q : FinPlace F) :
    Representation ℤ G (DKRayClass (ℓ := ℓ) (b := b) q) where
  toFun g := (fullRayAut q g).toAddMonoidHom.toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    exact fullRayAut_one q
  map_mul' g h := by
    apply LinearMap.ext
    exact fullRayAut_mul q g h


/-- A signed native lift of an actual layer automorphism. -/
def rayClassLift (s : G) : Gal(New.Ω / E) := (exists_layerAction b s).choose

/-- The sign of the chosen native lift. -/
def rayClassSign (s : G) : Bool := (exists_layerAction b s).choose_spec.choose

@[simp] theorem layerAction_rayClassLift (s : G) :
    layerAction (ℓ := ℓ) b (rayClassLift s) (rayClassSign s) = s :=
  (exists_layerAction b s).choose_spec.choose_spec

/-- Basis scalars are exactly the signed divisor twists. -/
theorem fullRayClass_basis_eq_twist (q : FinPlace F) (s : G)
    (x : (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule) :
    (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv
        (MonoidAlgebra.of ℤ G s • x) =
      brumerStarkRayClassAut (twistAutLayerField b (rayClassLift s) (rayClassSign s))
        (layerPlacesAbove_stable_twist b (rayClassLift s) (rayClassSign s) q)
        ((fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv x) := by
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  set a := rayClassLift s
  set ε := rayClassSign s
  have hs : layerAction (ℓ := ℓ) b a ε = s := layerAction_rayClassLift s
  clear_value a ε
  subst s
  rfl

/-- Expansion of the genuine full-ray group-ring scalar as the exact finite sum
of signed divisor twists used in the principal-correction theorem. -/
theorem fullRayClass_smul_eq_sum (q : FinPlace F) (θ : ℤ[G])
    (x : (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule) :
    (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv (θ • x) =
      ∑ s : G, θ.coeff s •
        brumerStarkRayClassAut (twistAutLayerField b (rayClassLift s) (rayClassSign s))
          (layerPlacesAbove_stable_twist b (rayClassLift s) (rayClassSign s) q)
          ((fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv x) := by
  classical
  induction θ using MonoidAlgebra.induction_linear with
  | zero =>
      simp only [zero_smul, map_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply, Finset.sum_const_zero]
  | add θ₁ θ₂ h₁ h₂ =>
      rw [add_smul, map_add, h₁, h₂, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  | single s n =>
      have hsingle : MonoidAlgebra.single s n • x =
          n • (MonoidAlgebra.single s (1 : ℤ) • x) := by
        rw [← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, map_zsmul]
      change n • (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv
        (MonoidAlgebra.of ℤ G s • x) = _
      rw [fullRayClass_basis_eq_twist]
      have hsum := Fintype.sum_eq_single (f := fun t : G =>
        (MonoidAlgebra.single s n).coeff t •
          brumerStarkRayClassAut (twistAutLayerField b (rayClassLift t) (rayClassSign t))
            (layerPlacesAbove_stable_twist b (rayClassLift t) (rayClassSign t) q)
            ((fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv x)) s
        (fun t hts => by simp [MonoidAlgebra.coeff_single_apply, Ne.symm hts])
      simpa [MonoidAlgebra.coeff_single_apply] using hsum.symm


/-- The source `normImage` on full ray classes is the actual divisor-star
correction used by `FullRayPrincipalCorrection`. -/
theorem fullRayClass_normImage_eq_starRange (q : FinPlace F) :
    normImage c (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule =
      LinearMap.range (LinearMap.id +
        (brumerStarkRayClassAut (twistAutLayerField b (1 : Gal(New.Ω / E)) true)
          (layerPlacesAbove_stable_twist b 1 true q)).toIntLinearEquiv.toLinearMap) := by
  rw [← normRange_moduleScalar_of_eq_normImage]
  have he (y : (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule) :
      (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv
          ((normMap (moduleScalar (MonoidAlgebra.of ℤ G c))) y) =
        (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv y +
          (brumerStarkRayClassAut (twistAutLayerField b (1 : Gal(New.Ω / E)) true)
            (layerPlacesAbove_stable_twist b 1 true q))
          ((fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv y) := by
    simp only [normMap, LinearMap.add_apply, LinearMap.id_apply, map_add,
      moduleScalar_apply, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    rfl
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv y, (he y).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.surjective y
    exact ⟨z, he z⟩

/-- DK Theorem 1.3's away-from-two Fitting membership on the genuine full dual
of `Clᵀ(H)` implies away-from-two annihilation of every original full ray class.
There is no odd-prime guard and no input unit or h9 conclusion. -/
theorem one_tmul_fullRayClass_of_dk13
    (q : FinPlace F) (θ : ℤ[G])
    (hfit :
      let R := minusGroupRing K G c
      letI : Algebra ℤ[G] R := minusScalarAlgebra K c
      let V := (contragredient (D := G)
        (N := (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule)).asModule
      letI : Finite (DKRayClass (ℓ := ℓ) (b := b) q) :=
        finite_brumerStark_rayClassGroup (finite_layerPlacesAbove b q)
      letI : Finite (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule :=
        Finite.of_equiv _ (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.toEquiv.symm
      letI : Finite V := Finite.of_equiv _ (contragredient (D := G)
        (N := (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule)).asModuleEquiv.toEquiv.symm
      letI : Module.Finite ℤ[G] V := Module.Finite.of_finite
      algebraMap ℤ[G] R (groupRingInvolution ℤ G θ) ∈
        New.Selmer.fitt R (R ⊗[ℤ[G]] V))
    (x : (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule) :
    (1 : K) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • x) :
      (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule ⧸
        normImage c (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule) = 0 := by
  let R := minusGroupRing K G c
  letI : Algebra ℤ[G] R := minusScalarAlgebra K c
  letI : Finite (DKRayClass (ℓ := ℓ) (b := b) q) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove b q)
  letI : Finite (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule :=
    Finite.of_equiv _ (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.toEquiv.symm
  letI : Finite (contragredient (D := G)
    (N := (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule)).asModule :=
    Finite.of_equiv _ (contragredient (D := G)
      (N := (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule)).asModuleEquiv.toEquiv.symm
  letI : Module.Finite ℤ[G] (contragredient (D := G)
    (N := (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule)).asModule :=
    Module.Finite.of_finite
  exact one_tmul_eq_zero_of_mem_fitt c (layerConj_sq b) θ hfit x


/-- The actual full-ray result in the power-of-two form consumed by the
unscaled principal-correction theorem. -/
theorem exists_two_pow_fullRayClass_of_dk13
    (q : FinPlace F) (θ : ℤ[G])
    (hfit :
      let R := minusGroupRing K G c
      letI : Algebra ℤ[G] R := minusScalarAlgebra K c
      let V := (contragredient (D := G)
        (N := (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule)).asModule
      letI : Finite (DKRayClass (ℓ := ℓ) (b := b) q) :=
        finite_brumerStark_rayClassGroup (finite_layerPlacesAbove b q)
      letI : Finite (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule :=
        Finite.of_equiv _ (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.toEquiv.symm
      letI : Finite V := Finite.of_equiv _ (contragredient (D := G)
        (N := (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule)).asModuleEquiv.toEquiv.symm
      letI : Module.Finite ℤ[G] V := Module.Finite.of_finite
      algebraMap ℤ[G] R (groupRingInvolution ℤ G θ) ∈
        New.Selmer.fitt R (R ⊗[ℤ[G]] V))
    (x : (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule) :
    ∃ m : ℕ, ((2 : ℤ) ^ m) • (Submodule.Quotient.mk (θ • x) :
      (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule ⧸
        normImage c (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule) = 0 := by
  exact DKSW.SourceAnnihilation.exists_two_pow_zsmul_eq_zero_of_one_tmul_eq_zero
    (one_tmul_fullRayClass_of_dk13 q θ hfit x)


#print axioms fullRayClassRepresentation
#print axioms fullRayClass_basis_eq_twist
#print axioms fullRayClass_smul_eq_sum
#print axioms fullRayClass_normImage_eq_starRange
#print axioms exists_two_pow_fullRayClass_of_dk13
#print axioms one_tmul_fullRayClass_of_dk13

end DKSW.AwayTwo.Layer
