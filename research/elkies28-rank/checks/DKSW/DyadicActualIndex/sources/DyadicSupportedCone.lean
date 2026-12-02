import New.Congruences.FirstOrder.RibetLayerMinusIndex
import New.Congruences.FirstOrder.LayerConductorTheta
import New.Congruences.FirstOrder.LayerConductorEuler

/-!
# Nonvanishing supported orders on the dyadic layer

Under the same decomposition hypothesis at every dyadic place that is used by
`dyadic_ribetIndexComparison_of_layer_cone_of_classCoeff`, the smoothed
Stickelberger element before the involution is nonzero at every character
orbit.  Consequently the supported character order is the full group ring;
its projection is not merely a quotient.
-/

noncomputable section

namespace New.OddPart.SelmerLayer.LayerRibetDatum

open New NumberField New.BrumerStark New.OddPart.RitterWeiss.Tate ERH.DKRibet
open scoped MonoidAlgebra TensorProduct

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω] [HasUnitSubStar E]

attribute [local instance] ribetLayerCommGroup layerBaseAlgebra layerRealAlgebra

local notation "G" => RibetLayerGroup p E b
local notation "L" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b))
local notation "B" => ℤ_[p][L]
local notation "σ" => layerMinusSpecialization p E b

/-- The Artin character attached to an orbit moves complex conjugation.  This
is the value-at-conjugation form of `orbitArtinCharacter_ne_one`. -/
theorem orbitArtinCharacter_at_conjugation_ne_one
    (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)
    (ι : PadicAlgCl p →+* ℂ) (j : CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) D.generator) :
    D.orbitArtinCharacter ι j (layerPlusConj p E b) ≠ 1 := by
  intro hc
  have h1 := D.orbitArtinCharacter_inverse ι j (layerPlusConj p E b)
  have hcinv : (layerConjugation p E b)⁻¹ = layerConjugation p E b :=
    inv_eq_of_mul_eq_one_right (layerConj_sq b)
  rw [hc, map_one, Units.val_one, layerQuotientRestriction_conj, hcinv,
    layerMinusSpecialization_conj, map_neg, map_one, map_neg, map_one] at h1
  norm_num at h1

/-- With complex conjugation in every dyadic decomposition group, the full
`p`-depleted and smoothed reading of the involuted Stickelberger element is
nonzero at every orbit. -/
theorem involutionTheta_ne_zero_of_decomp
    (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)
    (hSp : ∀ v ∈ placesDividing (maximalRealSubfield E) p,
      layerPlusConj p E b ∈
        (decompGroup Gal(Ω/maximalRealSubfield E) (placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup))
    (j : CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) D.generator) :
    CyclicRoster.valueAt D.cyclic j
      (groupRingInvolution ℤ_[p] L D.thetaSharp) ≠ 0 := by
  obtain ⟨ι⟩ := exists_padicAlgCl_embedding (p := p)
  intro hz
  have hread := D.reading_involution_thetaSharp_primesOver ι j
  have hz' : D.fieldReading j (groupRingInvolution ℤ_[p] L D.thetaSharp) = 0 :=
    congrArg Subtype.val hz
  rw [hz', map_zero] at hread
  obtain ⟨v, hv, fixed⟩ := exists_depleted_place_of_zero p E b D.q
    (layerPrimesOver p E) (D.orbitArtinCharacter ι j)
    (orbitArtinCharacter_at_conjugation_ne_one D M ι j) hread.symm
  obtain ⟨s, hs, hsc⟩ := hSp v ((mem_layerPrimesOver_iff v).1 hv)
  apply orbitArtinCharacter_at_conjugation_ne_one D M ι j
  rw [← hsc]
  have hc := fixed hs
  rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply,
    pullbackQZChar_apply] at hc
  exact hc

/-- Hence the supported orbit roster is the entire roster for the involuted
Stickelberger element. -/
theorem nonzeroOrbits_eq_univ_of_decomp
    (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)
    (hθ : M.theta = groupRingInvolution ℤ_[p] L D.thetaSharp)
    (hSp : ∀ v ∈ placesDividing (maximalRealSubfield E) p,
      layerPlusConj p E b ∈
        (decompGroup Gal(Ω/maximalRealSubfield E) (placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup)) :
    D.nonzeroOrbits M = Set.univ := by
  apply Set.eq_univ_of_forall
  intro j
  change CyclicRoster.valueAt D.cyclic j M.theta ≠ 0
  rw [hθ]
  exact involutionTheta_ne_zero_of_decomp D M hSp j

private theorem project_univ_injective
    (D : LayerRibetDatum (p := p) (E := E) (b := b)) :
    Function.Injective (@CyclicRoster.project ℤ_[p] (PadicAlgCl p) L _ _ _ _ D.generator D.cyclic Set.univ) := by
  intro x y hxy
  rw [← sub_eq_zero]
  apply CyclicRoster.project_joint (K := PadicAlgCl p) D.cyclic Set.univ (x - y)
  · rw [map_sub, hxy, sub_self]
  · apply Subtype.ext
    funext i
    exact False.elim (by simpa using i.property)

/-- In the fully nonvanishing dyadic situation, the projection to the
supported character order is a `ℤ_[p]`-algebra equivalence with the actual
signed group ring, rather than only a surjection. -/
def supportedOrderEquiv_of_decomp
    (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)
    (hθ : M.theta = groupRingInvolution ℤ_[p] L D.thetaSharp)
    (hSp : ∀ v ∈ placesDividing (maximalRealSubfield E) p,
      layerPlusConj p E b ∈
        (decompGroup Gal(Ω/maximalRealSubfield E) (placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup)) :
    let J := D.nonzeroOrbits M
    B ≃ₐ[ℤ_[p]] orbitCharGroupRing ℤ_[p] L
      (fun i : J ↦ CyclicRoster.Coeff i.val)
      (fun i ↦ CyclicRoster.reading D.cyclic i.val) := by
  dsimp only
  let π := CyclicRoster.project D.cyclic (D.nonzeroOrbits M)
  have hJ := nonzeroOrbits_eq_univ_of_decomp D M hθ hSp
  have hπ : Function.Bijective π := by
    constructor
    · intro x y hxy
      apply project_univ_injective D
      apply Subtype.ext
      funext j
      let jJ : D.nonzeroOrbits M := ⟨j.val, by
        rw [nonzeroOrbits_eq_univ_of_decomp D M hθ hSp]
        exact j.property⟩
      have hc := congrFun (congrArg Subtype.val hxy) jJ
      simpa only [π, CyclicRoster.project_value] using hc
    · exact orbitCharEvalToRing_surjective ℤ_[p] L _ _
  let e := RingEquiv.ofBijective π hπ
  apply AlgEquiv.ofRingEquiv (f := e)
  intro r
  exact (orbitCharEvalToRing ℤ_[p] L _ _).commutes r

#print axioms orbitArtinCharacter_at_conjugation_ne_one
#print axioms involutionTheta_ne_zero_of_decomp
#print axioms nonzeroOrbits_eq_univ_of_decomp
#print axioms supportedOrderEquiv_of_decomp

end New.OddPart.SelmerLayer.LayerRibetDatum
