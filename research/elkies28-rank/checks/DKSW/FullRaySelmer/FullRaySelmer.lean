import FullDualFitting
import LayerAwayTwo
import New.Congruences.BrumerStark.SelmerToClassDual
import New.Congruences.FirstOrder.RibetLayerGenerator

/-!
# The full ray-class dual as an Away(2) quotient of the actual Selmer module

The class projection sends a character `χ` to `χ - cχ`.  On the minus dual this
is `2χ`.  After inverting two, the projection is surjective even when the layer
prime is two.  Thus Fitting membership on the full-group Selmer module implies
the exact full-dual premise of the AwayTwo interface, without a square
presentation of the ray-class group itself.
-/

noncomputable section
set_option quotPrecheck false

open NumberField
open scoped MonoidAlgebra TensorProduct

namespace DKSW.FullRaySelmer

open New New.OddPart New.OddPart.SelmerLayer New.BrumerStark
open New.OddPart.RitterWeiss.Tate
open DKSW.AwayTwo DKSW.AwayTwo.Layer

variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]
attribute [local instance] layerBaseAlgebra ribetLayerCommGroup
local notation "F" => maximalRealSubfield E
local notation "H" => layerField ℓ E b
local notation "G" => RibetLayerGroup ℓ E b
local notation "c" => layerConjugation ℓ E b
local notation "T[" q "]" => layerPlacesAbove ℓ E b q
local notation "S" => placesDividing H ℓ
local notation "K₂" => Localization.Away (2 : ℤ)
local notation "R" => minusGroupRing K₂ G c
local notation "M" q => (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule
local notation "V" q => (contragredient (D := G) (N := (M q))).asModule

local instance : Fintype G := Fintype.ofFinite G
local instance : Algebra ℤ[G] R := minusScalarAlgebra K₂ c

private theorem stableS (g : G) :
    ∀ w, w ∈ S ↔ w.comap g.toRingEquiv.toRingHom ∈ S := by
  obtain ⟨a, ε, rfl⟩ := exists_layerAction b g
  exact placesDividing_stable_twist b a ε

private theorem stableT (q : FinPlace F) (g : G) :
    ∀ w, w ∈ T[ q ] ↔ w.comap g.toRingEquiv.toRingHom ∈ T[ q ] := by
  obtain ⟨a, ε, rfl⟩ := exists_layerAction b g
  exact layerPlacesAbove_stable_twist b a ε q

/-- The realized layer group inside the automorphisms stabilizing the two Selmer sets. -/
def layerPrimeStab (q : FinPlace F) : G →* primeStab S (T[ q ]) where
  toFun g := ⟨g.toRingEquiv, mem_primeStab_of_forall
    (fun w ↦ primeAct_mem_iff_of_comap g.toRingEquiv (stableS g) w)
    (fun w ↦ primeAct_mem_iff_of_comap g.toRingEquiv (stableT q g) w)⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' g h := by apply Subtype.ext; rfl

/-- The raw Selmer module as a module over the actual full layer group. -/
def selmerRepresentation (q : FinPlace F) : Representation ℤ G (Sel H S (T[ q ])) :=
  (Representation.ofDistribMulAction ℤ (primeStab S (T[ q ])) (Sel H S (T[ q ]))).comp
    (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q)

local notation "SelRep" q => (selmerRepresentation (ℓ := ℓ) (E := E) (b := b) q)

@[simp] theorem layerPrimeStab_toRingEquiv (q : FinPlace F) (g : G) :
    ((layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q g : RingAut H) : H ≃+* H) =
      g.toRingEquiv := rfl

theorem layerPrimeStab_conj (q : FinPlace F) :
    layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c = layerTwistAut (ℓ := ℓ) b q 1 true := by
  apply Subtype.ext
  rfl

theorem layerPrimeStab_generator (D : LayerRibetDatum (p := ℓ) (E := E) (b := b)) :
    layerPrimeStab (ℓ := ℓ) (E := E) (b := b) D.q (layerAction b D.gal false) =
      layerTwistAut (ℓ := ℓ) b D.q D.gal false := by
  apply Subtype.ext
  rfl

 theorem layerPrimeStab_mul_conj (q : FinPlace F) (g : G) :
    layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q g *
        layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c =
      layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c *
        layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q g := by
  rw [← map_mul, ← map_mul, mul_comm]

theorem fullRayClass_basis_eq_toRingEquiv (q : FinPlace F) (g : G)
    (x : M q) :
    (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv
        (MonoidAlgebra.of ℤ G g • x) =
      brumerStarkRayClassAut g.toRingEquiv (stableT q g)
        ((fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv x) := by
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  rfl

/-- A positive modulus killing the finite ray-class group. -/
def rayClassExponent (q : FinPlace F) : ℕ :=
  (@exists_exponent H _ _ (T[ q ]) (finite_layerPlacesAbove (E := E) b q)).choose

local notation "dexp" q => (rayClassExponent (ℓ := ℓ) (E := E) (b := b) q)

theorem rayClassExponent_pos (q : FinPlace F) : 0 < dexp q :=
  (@exists_exponent H _ _ (T[ q ]) (finite_layerPlacesAbove (E := E) b q)).choose_spec.1

/-- The chosen modulus makes every off-smoothing divisor principal. -/
theorem rayClassExponent_principal (q : FinPlace F) (d : divisorsOff H (T[ q ])) :
    (dexp q) • d ∈ principalDivisors H (T[ q ]) := by
  obtain ⟨α, hα⟩ :=
    (@exists_exponent H _ _ (T[ q ]) (finite_layerPlacesAbove (E := E) b q)).choose_spec.2
      d d.2
  exact ⟨α, Subtype.ext hα⟩

local instance (q : FinPlace F) : NeZero (dexp q) :=
  ⟨(rayClassExponent_pos q).ne'⟩

@[simp] theorem rayClassExponent_nsmul_eq_zero (q : FinPlace F)
    (x : DKRayClass (ℓ := ℓ) (b := b) q) : (dexp q) • x = 0 := by
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).2 (rayClassExponent_principal q d)

/-- Finite-coefficient characters of the actual ray-class quotient, identified
with its full `Q/Z` dual. -/
def rayClassCharacterToQZ (q : FinPlace F) :
    (DKRayClass (ℓ := ℓ) (b := b) q →+ ZMod (dexp q)) ≃+
      (DKRayClass (ℓ := ℓ) (b := b) q →+ QZ) :=
  DKSW.FullDualFitting.zmodHomEquivQZ (dexp q) (rayClassExponent_nsmul_eq_zero q)

/-- The same finite characters inside the representation-theoretic full dual. -/
def rayClassCharacterToDualQZ (q : FinPlace F) :
    (DKRayClass (ℓ := ℓ) (b := b) q →+ ZMod (dexp q)) →+ V q :=
  (dualPrecomp (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.toLinearMap).toAddMonoidHom.comp
    (rayClassCharacterToQZ q).toAddMonoidHom

/-- Descend an anti-invariant divisor character through principal divisors and
then include it in the full `Q/Z` dual. -/
def minusCharacterToQZ (q : FinPlace F) :
    minusChars H (T[ q ]) (dexp q) (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c) →+
      V q := by
  let P := principalDivisors H (T[ q ])
  let descend : minusChars H (T[ q ]) (dexp q)
      (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c) →+
        (DKRayClass (ℓ := ℓ) (b := b) q →+ ZMod (dexp q)) :=
    { toFun := fun χ ↦ QuotientAddGroup.lift P χ.1
        (fun p hp ↦ AddMonoidHom.mem_ker.2 (χ.2.1 p hp))
      map_zero' := by ext x; rfl
      map_add' := fun χ ψ ↦ by ext x; rfl }
  exact (rayClassCharacterToDualQZ q).comp descend

private theorem layerConj_embedding (q : FinPlace F) (φ : H →+* ℂ) (x : H) :
    φ ((layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c) • x) = starRingEnd ℂ (φ x) := by
  change φ (twistAutLayerField (ℓ := ℓ) b 1 true x) = starRingEnd ℂ (φ x)
  exact layerField_embedding_conj b φ x

private theorem layerPrimeStab_conj_sq (q : FinPlace F) :
    layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c *
      layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c = 1 := by
  rw [← map_mul, layerConj_sq, map_one]

/-- Evaluation of an element of the representation-wrapped full dual. -/
def fullDualEval (q : FinPlace F) (f : V q) : (M q) →+ QZ :=
  (contragredient (D := G) (N := (M q))).asModuleEquiv f

/-- The finite-coefficient dictionary is onto the entire representation-wrapped dual. -/
theorem rayClassCharacterToDualQZ_surjective (q : FinPlace F) :
    Function.Surjective (fun χ : DKRayClass (ℓ := ℓ) (b := b) q →+ ZMod (dexp q) ↦
      (rayClassCharacterToDualQZ q χ : V q)) := by
  intro f
  let f0 : DKRayClass (ℓ := ℓ) (b := b) q →+ QZ :=
    ((contragredient (D := G) (N := (M q))).asModuleEquiv f).comp
      (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.symm.toAddMonoidHom
  let χ := (rayClassCharacterToQZ q).symm f0
  refine ⟨χ, ?_⟩
  apply (contragredient (D := G) (N := (M q))).asModuleEquiv.injective
  apply AddMonoidHom.ext
  intro x
  change QZ.ofZMod (dexp q)
      (((rayClassCharacterToQZ q).symm f0)
        ((fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv x)) =
    (contragredient (D := G) (N := (M q))).asModuleEquiv f x
  change (rayClassCharacterToQZ q ((rayClassCharacterToQZ q).symm f0))
    ((fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv x) = _
  rw [(rayClassCharacterToQZ q).apply_symm_apply]
  rfl

/-- The same dictionary for an arbitrary class character, without imposing
anti-invariance. -/
def anyClassCharacterToQZ (q : FinPlace F)
    (χ : divisorsOff H (T[ q ]) →+ ZMod (dexp q))
    (hχ : ∀ p ∈ principalDivisors H (T[ q ]), χ p = 0) : V q :=
  rayClassCharacterToDualQZ q (QuotientAddGroup.lift _ χ
    (fun p hp ↦ AddMonoidHom.mem_ker.2 (hχ p hp)))

@[simp] theorem anyClassCharacterToQZ_apply_divisor (q : FinPlace F)
    (χ : divisorsOff H (T[ q ]) →+ ZMod (dexp q))
    (hχ : ∀ p ∈ principalDivisors H (T[ q ]), χ p = 0)
    (d : divisorsOff H (T[ q ])) (x : M q)
    (hx : (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv x =
      QuotientAddGroup.mk d) :
    fullDualEval q (anyClassCharacterToQZ q χ hχ) x = QZ.ofZMod (dexp q) (χ d) := by
  have hx' : x = (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.symm
      (QuotientAddGroup.mk d) := by
    rw [← hx, LinearEquiv.symm_apply_apply]
  subst x
  rfl

/-- The actual Selmer-to-full-dual projection, before extending coefficients. -/
def fullRayClassProj (q : FinPlace F) : (SelRep q).asModule →+ V q :=
  (minusCharacterToQZ q).comp
    (((classProjMinus (rayClassExponent_pos q) (rayClassExponent_principal q)
      (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c) (layerConj_embedding q)
      (layerPrimeStab_conj_sq q)).comp
        (Sel.shrink (Set.empty_subset S) (T[ q ]))).comp
          (SelRep q).asModuleEquiv.toAddMonoidHom)

@[simp] theorem minusCharacterToQZ_apply_divisor (q : FinPlace F)
    (χ : minusChars H (T[ q ]) (dexp q) (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c))
    (d : divisorsOff H (T[ q ])) (x : M q)
    (hx : (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv x =
      QuotientAddGroup.mk d) :
    fullDualEval q (minusCharacterToQZ q χ) x = QZ.ofZMod (dexp q) (χ.1 d) := by
  have hx' : x = (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.symm
      (QuotientAddGroup.mk d) := by
    rw [← hx, LinearEquiv.symm_apply_apply]
  subst x
  rfl

/-- Compatibility of the finite-character dictionary with inverse precomposition. -/
theorem minusCharacterToQZ_of_charAct (q : FinPlace F) (g : G)
    (χ χ' : minusChars H (T[ q ]) (dexp q)
      (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c))
    (hχ : χ'.1 = charAct (T[ q ]) (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q g) χ.1)
    (x : M q) :
    fullDualEval q (minusCharacterToQZ q χ') x =
      fullDualEval q ((MonoidAlgebra.of ℤ G g) • (minusCharacterToQZ q χ)) x := by
  rw [contragredient_basis_smul]
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk'_surjective (principalDivisors H (T[ q ]))
    ((fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv x)
  rw [minusCharacterToQZ_apply_divisor q χ' d x hd.symm]
  change QZ.ofZMod (dexp q) (χ'.1 d) =
    fullDualEval q (minusCharacterToQZ q χ) ((MonoidAlgebra.of ℤ G g⁻¹) • x)
  have hxa : (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv
      ((MonoidAlgebra.of ℤ G g⁻¹) • x) =
        QuotientAddGroup.mk (divOffAct (T[ q ])
          (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q g)⁻¹ d) := by
    rw [fullRayClass_basis_eq_toRingEquiv]
    rw [← hd]
    change (brumerStarkRayClassAut g⁻¹.toRingEquiv (stableT q g⁻¹)
      (QuotientAddGroup.mk d)) = QuotientAddGroup.mk (divOffAct (T[ q ])
        (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q g)⁻¹ d)
    rw [brumerStarkRayClassAut_mk]
    apply congrArg QuotientAddGroup.mk
    apply Subtype.ext
    apply Finsupp.ext
    intro w
    rfl
  rw [minusCharacterToQZ_apply_divisor q χ _ _ hxa, hχ]
  rfl

/-- The full projection intertwines every actual layer-group basis scalar. -/
theorem fullRayClassProj_basis (q : FinPlace F) (g : G) (x : (SelRep q).asModule) (z : M q) :
    fullDualEval q (fullRayClassProj q ((MonoidAlgebra.of ℤ G g) • x)) z =
      fullDualEval q ((MonoidAlgebra.of ℤ G g) • (fullRayClassProj q x)) z := by
  let y : Sel H S (T[ q ]) := (SelRep q).asModuleEquiv x
  let χ := (classProjMinus (rayClassExponent_pos q) (rayClassExponent_principal q)
    (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c) (layerConj_embedding q)
    (layerPrimeStab_conj_sq q)) (Sel.shrink (Set.empty_subset S) (T[ q ]) y)
  have hproj : (SelRep q).asModuleEquiv ((MonoidAlgebra.of ℤ G g) • x) =
      (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q g) • y := by
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    rfl
  have hchar :
      (((classProjMinus (rayClassExponent_pos q) (rayClassExponent_principal q)
        (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c) (layerConj_embedding q)
        (layerPrimeStab_conj_sq q)) (Sel.shrink (Set.empty_subset S) (T[ q ])
          ((SelRep q).asModuleEquiv ((MonoidAlgebra.of ℤ G g) • x)))) :
        divisorsOff H (T[ q ]) →+ ZMod (dexp q)) = charAct (T[ q ])
          (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q g) χ.1 := by
    rw [hproj, Sel.shrink_smul]
    exact classProj_smul (rayClassExponent_pos q) (rayClassExponent_principal q)
      (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c) (layerConj_embedding q)
      (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q g)
      (layerPrimeStab_mul_conj q g) (Sel.shrink (Set.empty_subset S) (T[ q ]) y)
  exact minusCharacterToQZ_of_charAct q g χ _ hchar z

/-- The actual Selmer-to-full-dual projection is group-ring linear. -/
def fullRayClassProjLinear (q : FinPlace F) :
    (SelRep q).asModule →ₗ[ℤ[G]] V q where
  toFun x := fullRayClassProj q x
  map_add' x y := map_add (fullRayClassProj q) x y
  map_smul' r x := by
    apply (contragredient (D := G) (N := (M q))).asModuleEquiv.injective
    apply AddMonoidHom.ext
    intro z
    change fullDualEval q (fullRayClassProj q (r • x)) z =
      fullDualEval q (r • (fullRayClassProj q x)) z
    induction r using MonoidAlgebra.induction_on with
    | of g => exact fullRayClassProj_basis q g x z
    | add r s hr hs =>
        simp only [add_smul, map_add]
        exact congrArg₂ (fun u v ↦ u + v) hr hs
    | smul n r hr =>
        calc
          fullDualEval q (fullRayClassProj q ((n • r) • x)) z =
              fullDualEval q (fullRayClassProj q (n • (r • x))) z :=
            congrArg (fun y ↦ fullDualEval q (fullRayClassProj q y) z) (smul_assoc n r x)
          _ = n • fullDualEval q (fullRayClassProj q (r • x)) z := by
            simp only [fullDualEval, map_zsmul, AddMonoidHom.smul_apply]
          _ = n • fullDualEval q (r • (fullRayClassProj q x)) z :=
            congrArg (fun t : QZ ↦ n • t) hr
          _ = fullDualEval q ((n • r) • (fullRayClassProj q x)) z := by
            simp only [smul_assoc, fullDualEval, map_zsmul, AddMonoidHom.smul_apply]

/-- Every full-dual character has a Selmer preimage under `1-c`.  This is the
arithmetic content behind surjectivity after inverting two. -/
theorem exists_fullRayClassProj_sub_conj (q : FinPlace F) (f : V q) :
    ∃ x : (SelRep q).asModule,
      fullRayClassProjLinear q x = f - (MonoidAlgebra.of ℤ G c) • f := by
  obtain ⟨χ, hχ⟩ := rayClassCharacterToDualQZ_surjective q f
  let P := principalDivisors H (T[ q ])
  let χD : divisorsOff H (T[ q ]) →+ ZMod (dexp q) :=
    χ.comp (QuotientAddGroup.mk' P)
  have hχD : ∀ p ∈ P, χD p = 0 := by
    intro p hp
    change χ (QuotientAddGroup.mk p) = 0
    rw [(QuotientAddGroup.eq_zero_iff p).2 hp, map_zero]
  have hany : anyClassCharacterToQZ q χD hχD = f := by
    rw [← hχ]
    apply congrArg (rayClassCharacterToDualQZ q)
    apply AddMonoidHom.ext
    intro z
    obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective P z
    rfl
  obtain ⟨y, hy⟩ := exists_classProj_eq (rayClassExponent_pos q)
    (rayClassExponent_principal q) (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c)
    (layerConj_embedding q) χD hχD
  obtain ⟨x₀, hx₀⟩ := Sel.shrink_surjective (Set.empty_subset S) (T[ q ]) y
  let x : (SelRep q).asModule := (SelRep q).asModuleEquiv.symm x₀
  refine ⟨x, ?_⟩
  rw [← hany, contragredient_basis_smul]
  apply (contragredient (D := G) (N := (M q))).asModuleEquiv.injective
  apply AddMonoidHom.ext
  intro z
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk'_surjective P
    ((fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv z)
  change fullDualEval q
      (minusCharacterToQZ q ((classProjMinus (rayClassExponent_pos q)
        (rayClassExponent_principal q) (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c)
        (layerConj_embedding q) (layerPrimeStab_conj_sq q))
        (Sel.shrink (Set.empty_subset S) (T[ q ]) x₀))) z =
    fullDualEval q (anyClassCharacterToQZ q χD hχD) z -
      fullDualEval q (anyClassCharacterToQZ q χD hχD) ((MonoidAlgebra.of ℤ G c⁻¹) • z)
  rw [hx₀, minusCharacterToQZ_apply_divisor q _ d z hd.symm,
    anyClassCharacterToQZ_apply_divisor q χD hχD d z hd.symm]
  have hxa : (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv
      ((MonoidAlgebra.of ℤ G c⁻¹) • z) =
        QuotientAddGroup.mk (divOffAct (T[ q ])
          (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c)⁻¹ d) := by
    rw [fullRayClass_basis_eq_toRingEquiv]
    rw [← hd]
    change (brumerStarkRayClassAut c⁻¹.toRingEquiv (stableT q c⁻¹)
      (QuotientAddGroup.mk d)) = QuotientAddGroup.mk (divOffAct (T[ q ])
        (layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c)⁻¹ d)
    rw [brumerStarkRayClassAut_mk]
    apply congrArg QuotientAddGroup.mk
    apply Subtype.ext
    apply Finsupp.ext
    intro w
    rfl
  rw [anyClassCharacterToQZ_apply_divisor q χD hχD _ _ hxa]
  simp only [classProjMinus, AddMonoidHom.sub_apply, map_sub, charAct_apply]
  rw [← map_sub]
  congr 1
  exact DFunLike.congr_fun hy d

/-- Extension of the projection to the genuine Away(2) minus coefficient ring. -/
def fullRayClassProjBaseChange (q : FinPlace F) :
    R ⊗[ℤ[G]] (SelRep q).asModule →ₗ[R] R ⊗[ℤ[G]] V q :=
  (fullRayClassProjLinear q).baseChange R

/-- The two coefficient identifications used to prove surjectivity. -/
def selmerCoefficientEquiv (q : FinPlace F) :=
  minusModuleCoefficientLinear K₂ c (SelRep q).asModule

def dualCoefficientEquiv (q : FinPlace F) :=
  minusModuleCoefficientLinear K₂ c (V q)

@[simp] theorem dualCoefficientEquiv_apply (q : FinPlace F)
    (z : R ⊗[ℤ[G]] V q) :
    (dualCoefficientEquiv (ℓ := ℓ) (E := E) (b := b) q) z =
      minusModuleCoefficientEquiv K₂ c (V q) z := rfl

/-- The projection written between coefficient-changing minus quotients. -/
def fullRayClassProjCompare (q : FinPlace F) :
    (K₂ ⊗[ℤ] (((SelRep q).asModule) ⧸ normImage c (SelRep q).asModule)) →ₗ[K₂]
      (K₂ ⊗[ℤ] ((V q) ⧸ normImage c (V q))) :=
  (dualCoefficientEquiv q).toLinearMap ∘ₗ
    ((fullRayClassProjBaseChange q).restrictScalars K₂) ∘ₗ
      (selmerCoefficientEquiv q).symm.toLinearMap

@[simp] theorem fullDual_mk_sub_conj (q : FinPlace F) (f : V q) :
    (Submodule.Quotient.mk (f - (MonoidAlgebra.of ℤ G c) • f) : (V q) ⧸ normImage c (V q)) =
      (2 : ℤ) • (Submodule.Quotient.mk f : (V q) ⧸ normImage c (V q)) := by
  have h0 : (Submodule.Quotient.mk (f + (MonoidAlgebra.of ℤ G c) • f) :
      (V q) ⧸ normImage c (V q)) = 0 := by
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨f, rfl⟩
  have hc : (Submodule.Quotient.mk ((MonoidAlgebra.of ℤ G c) • f) :
      (V q) ⧸ normImage c (V q)) = -Submodule.Quotient.mk f := by
    apply eq_neg_of_add_eq_zero_right
    exact h0
  rw [Submodule.Quotient.mk_sub, hc]
  simp only [sub_neg_eq_add]
  exact (two_nsmul _).symm

@[simp] theorem fullRayClassProjCompare_algebraMap_tmul (q : FinPlace F)
    (a : K₂) (x : (SelRep q).asModule) :
    fullRayClassProjCompare q (selmerCoefficientEquiv q
      (algebraMap K₂ R a ⊗ₜ[ℤ[G]] x)) =
        a ⊗ₜ[ℤ] (Submodule.Quotient.mk (fullRayClassProjLinear q x) :
          (V q) ⧸ normImage c (V q)) := by
  simp only [fullRayClassProjCompare, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  simp only [fullRayClassProjBaseChange, LinearMap.baseChange_tmul]
  change (minusModuleCoefficientEquiv K₂ c (V q))
    (Ideal.Quotient.mk _ (MonoidAlgebra.single (1 : G) a) ⊗ₜ[ℤ[G]]
      fullRayClassProjLinear q x) = _
  simpa only [Algebra.smul_def, MonoidAlgebra.coe_algebraMap, map_one, one_smul,
    Algebra.algebraMap_self, RingHom.id_apply, Function.comp_apply, mul_one] using
    (minusModuleCoefficientEquiv_tmul (O := K₂) c (V q) a 1 (fullRayClassProjLinear q x))

theorem fullRayClassProjCompare_two_tmul_mem_range (q : FinPlace F)
    (a : K₂) (f : V q) :
    (2 : K₂) • (a ⊗ₜ[ℤ] (Submodule.Quotient.mk f : (V q) ⧸ normImage c (V q))) ∈
      LinearMap.range (fullRayClassProjCompare q) := by
  obtain ⟨x, hx⟩ := exists_fullRayClassProj_sub_conj q f
  refine ⟨selmerCoefficientEquiv q (algebraMap K₂ R a ⊗ₜ[ℤ[G]] x), ?_⟩
  rw [fullRayClassProjCompare_algebraMap_tmul, hx, fullDual_mk_sub_conj]
  calc
    a ⊗ₜ[ℤ] ((2 : ℤ) • (Submodule.Quotient.mk f : (V q) ⧸ normImage c (V q))) =
        ((2 : ℤ) • a) ⊗ₜ[ℤ] (Submodule.Quotient.mk f : (V q) ⧸ normImage c (V q)) :=
      (TensorProduct.CompatibleSMul.smul_tmul (2 : ℤ) a
        (Submodule.Quotient.mk f : (V q) ⧸ normImage c (V q))).symm
    _ = (2 : K₂) • (a ⊗ₜ[ℤ] (Submodule.Quotient.mk f : (V q) ⧸ normImage c (V q))) := by
      rw [TensorProduct.smul_tmul']
      simp [smul_eq_mul]

private theorem twoUnitAway : IsUnit (2 : K₂) := by
  simpa only [map_pow, pow_one, map_ofNat] using
    (@IsLocalization.Away.algebraMap_pow_isUnit ℤ _ K₂ _ _ (2 : ℤ) _ 1)

theorem fullRayClassProjCompare_surjective (q : FinPlace F) :
    Function.Surjective (fullRayClassProjCompare (ℓ := ℓ) (E := E) (b := b) q) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
      obtain ⟨x, hx⟩ := hz
      obtain ⟨y, hy⟩ := hw
      exact ⟨x + y, by rw [map_add, hx, hy]⟩
  | tmul a v =>
      obtain ⟨f, rfl⟩ := (normImage c (V q)).mkQ_surjective v
      have hm := (LinearMap.range (fullRayClassProjCompare (ℓ := ℓ) (E := E) (b := b) q)).smul_mem_iff_of_isUnit
        (x := a ⊗ₜ[ℤ] (Submodule.Quotient.mk f : (V q) ⧸ normImage c (V q))) twoUnitAway
      obtain ⟨y, hy⟩ := hm.mp (fullRayClassProjCompare_two_tmul_mem_range q a f)
      exact ⟨y, hy⟩

/-- The base-changed projection remains onto over the full minus ring. -/
theorem fullRayClassProjBaseChange_surjective (q : FinPlace F) :
    Function.Surjective (fullRayClassProjBaseChange (ℓ := ℓ) (E := E) (b := b) q) := by
  intro z
  obtain ⟨y, hy⟩ := fullRayClassProjCompare_surjective q (dualCoefficientEquiv (ℓ := ℓ) (E := E) (b := b) q z)
  refine ⟨(selmerCoefficientEquiv q).symm y, ?_⟩
  apply (dualCoefficientEquiv q).injective
  exact hy

/-- The raw Selmer module is finitely generated over `Z` by the source's actual
arithmetic finiteness theorem. -/
theorem selmer_moduleFinite_int (q : FinPlace F) : Module.Finite ℤ (Sel H S (T[ q ])) := by
  letI : Finite (DKRayClass (ℓ := ℓ) (b := b) q) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove (E := E) b q)
  have hS : (S \ T[ q ]).Finite :=
    (New.finite_natCast_mem (K := H) ℓ).subset Set.sdiff_subset
  exact Sel.finite hS

local instance selmerIntegral_moduleFinite (q : FinPlace F) :
    Module.Finite ℤ[G] (SelRep q).asModule := by
  letI : Module.Finite ℤ (SelRep q).asModule := selmer_moduleFinite_int q
  exact Module.Finite.of_restrictScalars_finite ℤ ℤ[G] (SelRep q).asModule

local instance selmerBaseChange_moduleFinite (q : FinPlace F) :
    Module.Finite R (R ⊗[ℤ[G]] (SelRep q).asModule) := inferInstance

local instance fullRayDualBaseChange_moduleFinite (q : FinPlace F) :
    Module.Finite R (R ⊗[ℤ[G]] V q) := by
  letI : Finite (DKRayClass (ℓ := ℓ) (b := b) q) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove (E := E) b q)
  letI : Finite (M q) := Finite.of_equiv _
    (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.toEquiv.symm
  letI : Finite (V q) := Finite.of_equiv _
    (contragredient (D := G) (N := (M q))).asModuleEquiv.toEquiv.symm
  letI : Module.Finite ℤ[G] (V q) := Module.Finite.of_finite
  infer_instance

/-- Fitting ideals pass from the actual full-group Selmer module to the full
ray-class dual.  No square presentation of the ray-class group is used. -/
theorem fitt_selmer_le_fullRayDual (q : FinPlace F)
    [Module.Finite R (R ⊗[ℤ[G]] (SelRep q).asModule)]
    [Module.Finite R (R ⊗[ℤ[G]] V q)] :
    New.Selmer.fitt R (R ⊗[ℤ[G]] (SelRep q).asModule) ≤
      New.Selmer.fitt R (R ⊗[ℤ[G]] V q) :=
  New.Selmer.fitt_le_of_surjective (fullRayClassProjBaseChange q)
    (fullRayClassProjBaseChange_surjective q)

/-- The normalized Selmer Fitting premise gives exactly the normalized
full-dual premise, with the same inverse-Stickelberger representative. -/
theorem mem_fitt_fullRayDual_of_normalized_selmer (q : FinPlace F) (θ : ℤ[G])
    (hθ : algebraMap ℤ[G] R (groupRingInvolution ℤ G θ) ∈
      New.Selmer.fitt R (R ⊗[ℤ[G]] (SelRep q).asModule)) :
    algebraMap ℤ[G] R (groupRingInvolution ℤ G θ) ∈
      New.Selmer.fitt R (R ⊗[ℤ[G]] V q) :=
  fitt_selmer_le_fullRayDual q hθ

/-- Consequently the existing AwayTwo consumer gives its exact arithmetic
relation on the original full ray classes, without R48's class-square input. -/
theorem one_tmul_fullRayClass_of_normalized_selmer (q : FinPlace F) (θ : ℤ[G])
    (hθ : algebraMap ℤ[G] R (groupRingInvolution ℤ G θ) ∈
      New.Selmer.fitt R (R ⊗[ℤ[G]] (SelRep q).asModule)) (x : M q) :
    (1 : K₂) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • x) : (M q) ⧸ normImage c (M q)) = 0 := by
  letI : Finite (DKRayClass (ℓ := ℓ) (b := b) q) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove (E := E) b q)
  letI : Finite (M q) := Finite.of_equiv _
    (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.toEquiv.symm
  letI : Finite (V q) := Finite.of_equiv _
    (contragredient (D := G) (N := (M q))).asModuleEquiv.toEquiv.symm
  letI : Module.Finite ℤ[G] (V q) := Module.Finite.of_finite
  exact one_tmul_fullRayClass_of_dk13 q θ (mem_fitt_fullRayDual_of_normalized_selmer q θ hθ) x

/-- The norm image in the representation wrapper is exactly the plus range
used by the source's `Sel.Minus` quotient. -/
theorem selmer_normImage_eq_plusRange (q : FinPlace F) :
    (normImage c (SelRep q).asModule).map (SelRep q).asModuleEquiv.toLinearMap =
      (Sel.plusRange S (T[ q ]) (layerTwistAut (ℓ := ℓ) b q 1 true)).toIntSubmodule := by
  let e := (SelRep q).asModuleEquiv
  let c₀ := layerTwistAut (ℓ := ℓ) b q 1 true
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, rfl⟩ := hz
    change e (w + (MonoidAlgebra.of ℤ G c) • w) ∈
      (Sel.plusRange S (T[ q ]) c₀).toIntSubmodule
    refine ⟨e w, ?_⟩
    change e w + Sel.act S (T[ q ]) c₀ (e w) = e (w + (MonoidAlgebra.of ℤ G c) • w)
    rw [map_add, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    rfl
  · intro hy
    obtain ⟨w, hw⟩ := hy
    rw [← hw]
    refine ⟨e.symm w + (MonoidAlgebra.of ℤ G c) • e.symm w, ⟨e.symm w, rfl⟩, ?_⟩
    change e (e.symm w + (MonoidAlgebra.of ℤ G c) • e.symm w) =
      w + Sel.act S (T[ q ]) c₀ w
    rw [map_add, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    simp [e]
    change (SelRep q).asModuleEquiv w +
      ((layerPrimeStab (ℓ := ℓ) (E := E) (b := b) q c) • (SelRep q).asModuleEquiv w) = _
    rw [layerPrimeStab_conj]
    rfl

/-- The integral minus quotient is literally the `Sel.Minus` module underlying
`D.selmer`, not a manufactured replacement. -/
def selmerMinusEquiv (q : FinPlace F) :
    (((SelRep q).asModule) ⧸ normImage c (SelRep q).asModule) ≃ₗ[ℤ]
      Sel.Minus S (T[ q ]) (layerTwistAut (ℓ := ℓ) b q 1 true) :=
  Submodule.Quotient.equiv _ _ (SelRep q).asModuleEquiv (selmer_normImage_eq_plusRange q)

/-- The full-group generator action becomes the exact endomorphism polynomially
used in `LayerRibetDatum.selmer`. -/
theorem selmerMinusEquiv_generator (D : LayerRibetDatum (p := ℓ) (E := E) (b := b))
    (x : (SelRep D.q).asModule) :
    selmerMinusEquiv D.q (Submodule.Quotient.mk
        ((MonoidAlgebra.of ℤ G (layerAction b D.gal false)) • x)) =
      Sel.minusAct S (T[ D.q ]) (layerTwistAut (ℓ := ℓ) b D.q 1 true)
        (layerTwistAut (ℓ := ℓ) b D.q D.gal false) (layerTwistAut_mul_conj b D.q D.gal)
        (selmerMinusEquiv D.q (Submodule.Quotient.mk x)) := by
  change QuotientAddGroup.mk ((SelRep D.q).asModuleEquiv
    ((MonoidAlgebra.of ℤ G (layerAction b D.gal false)) • x)) =
    Sel.minusAct S (T[ D.q ]) (layerTwistAut (ℓ := ℓ) b D.q 1 true)
      (layerTwistAut (ℓ := ℓ) b D.q D.gal false) (layerTwistAut_mul_conj b D.q D.gal)
      (QuotientAddGroup.mk ((SelRep D.q).asModuleEquiv x))
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  change QuotientAddGroup.mk
    ((layerPrimeStab (ℓ := ℓ) (E := E) (b := b) D.q (layerAction b D.gal false)) •
      (SelRep D.q).asModuleEquiv x) = _
  rw [layerPrimeStab_generator]
  rfl

end DKSW.FullRaySelmer
