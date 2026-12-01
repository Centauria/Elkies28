import New.Congruences.FirstOrder.RitterWeissRayAction

/-!
# Transport of full idelic dyadic annihilation to divisor ray classes

The canonical equivalence
`New.OddPart.ideleRayClassGroupEmptyEquivBrumerStark` concerns `S = ∅`, hence
the full DKSW ray class group `Cl^T(H)`, not an `S_2`-localized class group.
Its proved twist-equivariance induces an equivalence of the `(1+c)` quotients
and of their dyadic base changes.  Consequently a finite-sum dyadic
annihilation identity on full idelic classes is literally the same identity on
`New.BrumerStark.divisorsOff / principalDivisors`.

No annihilation, Fitting, or unit statement is assumed in this file.
-/

noncomputable section

open NumberField
open scoped TensorProduct

namespace DKSW.IdeleIdealTransport

section MinusQuotient

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]

/-- The `(1+c)` correction submodule, with the actual additive automorphism. -/
abbrev correction (c : U ≃+ U) : Submodule ℤ U :=
  LinearMap.range (LinearMap.id + c.toIntLinearEquiv.toLinearMap)

/-- An additive equivalence intertwining conjugations identifies their ranges. -/
theorem map_correction (e : U ≃+ V) (cU : U ≃+ U) (cV : V ≃+ V)
    (hc : ∀ x, e (cU x) = cV (e x)) :
    (correction cU).map e.toIntLinearEquiv.toLinearMap = correction cV := by
  ext y
  constructor
  · rintro ⟨x, ⟨u, rfl⟩, rfl⟩
    refine ⟨e u, ?_⟩
    change e u + cV (e u) = e (u + cU u)
    rw [map_add, hc]
  · rintro ⟨v, rfl⟩
    let x : U := e.symm v + cU (e.symm v)
    refine ⟨x, ⟨e.symm v, rfl⟩, ?_⟩
    change e (e.symm v + cU (e.symm v)) = v + cV v
    rw [map_add, e.apply_symm_apply, hc, e.apply_symm_apply]

/-- Transport the minus quotient along an equivalence intertwining `c`. -/
def minusEquiv (e : U ≃+ V) (cU : U ≃+ U) (cV : V ≃+ V)
    (hc : ∀ x, e (cU x) = cV (e x)) :
    (U ⧸ correction cU) ≃ₗ[ℤ] (V ⧸ correction cV) :=
  Submodule.Quotient.equiv _ _ e.toIntLinearEquiv (map_correction e cU cV hc)

@[simp] theorem minusEquiv_mk (e : U ≃+ V) (cU : U ≃+ U) (cV : V ≃+ V)
    (hc : ∀ x, e (cU x) = cV (e x)) (x : U) :
    minusEquiv e cU cV hc (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e x) := rfl

/-- Base-change the minus-quotient equivalence to the dyadic integers. -/
def dyadicMinusEquiv (e : U ≃+ V) (cU : U ≃+ U) (cV : V ≃+ V)
    (hc : ∀ x, e (cU x) = cV (e x)) :
    (ℤ_[2] ⊗[ℤ] (U ⧸ correction cU)) ≃ₗ[ℤ_[2]]
      (ℤ_[2] ⊗[ℤ] (V ⧸ correction cV)) :=
  (minusEquiv e cU cV hc).baseChange ℤ ℤ_[2] _ _

@[simp] theorem dyadicMinusEquiv_tmul (e : U ≃+ V) (cU : U ≃+ U) (cV : V ≃+ V)
    (hc : ∀ x, e (cU x) = cV (e x)) (a : ℤ_[2]) (x : U) :
    dyadicMinusEquiv e cU cV hc (a ⊗ₜ[ℤ] Submodule.Quotient.mk x) =
      a ⊗ₜ[ℤ] Submodule.Quotient.mk (e x) := rfl

/-- Transport a finite-sum tensor-zero relation, retaining each actual action. -/
theorem dyadic_sum_eq_zero_of_equiv {ι : Type*} [Fintype ι]
    (e : U ≃+ V) (cU : U ≃+ U) (cV : V ≃+ V)
    (hc : ∀ x, e (cU x) = cV (e x))
    (aU : ι → U ≃+ U) (aV : ι → V ≃+ V)
    (ha : ∀ i x, e (aU i x) = aV i (e x)) (θ : ι → ℤ) (y : V)
    (hy : (1 : ℤ_[2]) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk (∑ i, θ i • aU i (e.symm y)) : U ⧸ correction cU) = 0) :
    (1 : ℤ_[2]) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk (∑ i, θ i • aV i y) : V ⧸ correction cV) = 0 := by
  have h := congrArg (dyadicMinusEquiv e cU cV hc) hy
  rw [map_zero] at h
  simpa only [dyadicMinusEquiv_tmul, map_sum, map_zsmul, minusEquiv_mk,
    e.apply_symm_apply, ha] using h

/-- The same minus-quotient equivalence after inverting two. -/
def awayTwoMinusEquiv (e : U ≃+ V) (cU : U ≃+ U) (cV : V ≃+ V)
    (hc : ∀ x, e (cU x) = cV (e x)) :
    (Localization.Away (2 : ℤ) ⊗[ℤ] (U ⧸ correction cU)) ≃ₗ[ℤ]
      (Localization.Away (2 : ℤ) ⊗[ℤ] (V ⧸ correction cV)) :=
  TensorProduct.congr (LinearEquiv.refl ℤ (Localization.Away (2 : ℤ)))
    (minusEquiv e cU cV hc)

@[simp] theorem awayTwoMinusEquiv_tmul (e : U ≃+ V) (cU : U ≃+ U) (cV : V ≃+ V)
    (hc : ∀ x, e (cU x) = cV (e x)) (a : Localization.Away (2 : ℤ)) (x : U) :
    awayTwoMinusEquiv e cU cV hc (a ⊗ₜ[ℤ] Submodule.Quotient.mk x) =
      a ⊗ₜ[ℤ] Submodule.Quotient.mk (e x) := rfl

/-- Away-from-two tensor relations are transported on exactly the same finite
linear combination of representatives as the dyadic relations above. -/
theorem awayTwo_sum_eq_zero_of_equiv {ι : Type*} [Fintype ι]
    (e : U ≃+ V) (cU : U ≃+ U) (cV : V ≃+ V)
    (hc : ∀ x, e (cU x) = cV (e x))
    (aU : ι → U ≃+ U) (aV : ι → V ≃+ V)
    (ha : ∀ i x, e (aU i x) = aV i (e x)) (θ : ι → ℤ) (y : V)
    (hy : (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk (∑ i, θ i • aU i (e.symm y)) : U ⧸ correction cU) = 0) :
    (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk (∑ i, θ i • aV i y) : V ⧸ correction cV) = 0 := by
  have h := congrArg (awayTwoMinusEquiv e cU cV hc) hy
  rw [map_zero] at h
  simpa only [awayTwoMinusEquiv_tmul, map_sum, map_zsmul, minusEquiv_mk,
    e.apply_symm_apply, ha] using h

end MinusQuotient

section Layer

open New New.OddPart

variable {ℓ : ℕ} [New.ThePrime ℓ]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))

local notation "H" => layerField ℓ E b
local notation "T" => layerPlacesAbove ℓ E b q
local notation "R" => Additive (New.IdeleRayClassGroup H ∅ T)
local notation "C" => New.BrumerStark.divisorsOff H T ⧸
  New.BrumerStark.principalDivisors H T

/-- On the actual unlocalized layer ray group, the canonical bridge intertwines
complex conjugation with the divisor action. -/
theorem canonicalEquiv_star (x : R) :
    ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b q)
      ((starRayClassAut b (empty_stable_twist b 1 true)
        (layerPlacesAbove_stable_twist b 1 true q)).toAdditive x) =
    brumerStarkRayClassAut (twistAutLayerField b 1 true)
      (layerPlacesAbove_stable_twist b 1 true q)
      (ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b q) x) :=
  ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut 1 true
    (finite_layerPlacesAbove b q) (layerPlacesAbove_stable_twist b 1 true q) x

/-- **Full-ray dyadic transport.**  A finite weighted sum of actual layer twists
has zero dyadic minus class on `Cl^T(H)` in idelic form iff its corresponding
sum has zero dyadic minus class on the literal `New.BrumerStark` divisor ray
classes.  This is the `S = ∅` group occurring in DKSW (9), not the `S_2`-localized
group used by the analytic class-field dictionary. -/
theorem divisor_dyadic_sum_eq_zero_of_idelic {ι : Type*} [Fintype ι]
    (g : ι → Gal(New.Ω / E)) (ε : ι → Bool) (θ : ι → ℤ)
    (hθ : ∀ x : R,
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          (∑ i, θ i • (twistRayClassAut b (g i) (ε i)
            (empty_stable_twist b (g i) (ε i))
            (layerPlacesAbove_stable_twist b (g i) (ε i) q)).toAdditive x) :
          R ⧸ correction (starRayClassAut b (empty_stable_twist b 1 true)
            (layerPlacesAbove_stable_twist b 1 true q)).toAdditive) = 0)
    (y : C) :
    (1 : ℤ_[2]) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk
        (∑ i, θ i • brumerStarkRayClassAut (twistAutLayerField b (g i) (ε i))
          (layerPlacesAbove_stable_twist b (g i) (ε i) q) y) :
        C ⧸ correction (brumerStarkRayClassAut (twistAutLayerField b 1 true)
          (layerPlacesAbove_stable_twist b 1 true q))) = 0 := by
  let e : R ≃+ C := ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b q)
  let cI : R ≃+ R := (starRayClassAut b (empty_stable_twist b 1 true)
    (layerPlacesAbove_stable_twist b 1 true q)).toAdditive
  let cD : C ≃+ C := brumerStarkRayClassAut (twistAutLayerField b 1 true)
    (layerPlacesAbove_stable_twist b 1 true q)
  let aI : ι → R ≃+ R := fun i => (twistRayClassAut b (g i) (ε i)
    (empty_stable_twist b (g i) (ε i))
    (layerPlacesAbove_stable_twist b (g i) (ε i) q)).toAdditive
  let aD : ι → C ≃+ C := fun i => brumerStarkRayClassAut
    (twistAutLayerField b (g i) (ε i)) (layerPlacesAbove_stable_twist b (g i) (ε i) q)
  have hc : ∀ x, e (cI x) = cD (e x) := canonicalEquiv_star b q
  have ha : ∀ i x, e (aI i x) = aD i (e x) := fun i x =>
    ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut (g i) (ε i)
      (finite_layerPlacesAbove b q) (layerPlacesAbove_stable_twist b (g i) (ε i) q) x
  exact dyadic_sum_eq_zero_of_equiv e cI cD hc aI aD ha θ y (hθ (e.symm y))

/-- The identical full-ray finite sum, transported after inverting two. -/
theorem divisor_awayTwo_sum_eq_zero_of_idelic {ι : Type*} [Fintype ι]
    (g : ι → Gal(New.Ω / E)) (ε : ι → Bool) (θ : ι → ℤ)
    (hθ : ∀ x : R,
      (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          (∑ i, θ i • (twistRayClassAut b (g i) (ε i)
            (empty_stable_twist b (g i) (ε i))
            (layerPlacesAbove_stable_twist b (g i) (ε i) q)).toAdditive x) :
          R ⧸ correction (starRayClassAut b (empty_stable_twist b 1 true)
            (layerPlacesAbove_stable_twist b 1 true q)).toAdditive) = 0)
    (y : C) :
    (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk
        (∑ i, θ i • brumerStarkRayClassAut (twistAutLayerField b (g i) (ε i))
          (layerPlacesAbove_stable_twist b (g i) (ε i) q) y) :
        C ⧸ correction (brumerStarkRayClassAut (twistAutLayerField b 1 true)
          (layerPlacesAbove_stable_twist b 1 true q))) = 0 := by
  let e : R ≃+ C := ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b q)
  let cI : R ≃+ R := (starRayClassAut b (empty_stable_twist b 1 true)
    (layerPlacesAbove_stable_twist b 1 true q)).toAdditive
  let cD : C ≃+ C := brumerStarkRayClassAut (twistAutLayerField b 1 true)
    (layerPlacesAbove_stable_twist b 1 true q)
  let aI : ι → R ≃+ R := fun i => (twistRayClassAut b (g i) (ε i)
    (empty_stable_twist b (g i) (ε i))
    (layerPlacesAbove_stable_twist b (g i) (ε i) q)).toAdditive
  let aD : ι → C ≃+ C := fun i => brumerStarkRayClassAut
    (twistAutLayerField b (g i) (ε i)) (layerPlacesAbove_stable_twist b (g i) (ε i) q)
  have hc : ∀ x, e (cI x) = cD (e x) := canonicalEquiv_star b q
  have ha : ∀ i x, e (aI i x) = aD i (e x) := fun i x =>
    ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut (g i) (ε i)
      (finite_layerPlacesAbove b q) (layerPlacesAbove_stable_twist b (g i) (ε i) q) x
  exact awayTwo_sum_eq_zero_of_equiv e cI cD hc aI aD ha θ y (hθ (e.symm y))

#print axioms DKSW.IdeleIdealTransport.map_correction
#print axioms DKSW.IdeleIdealTransport.dyadic_sum_eq_zero_of_equiv
#print axioms DKSW.IdeleIdealTransport.awayTwo_sum_eq_zero_of_equiv
#print axioms DKSW.IdeleIdealTransport.canonicalEquiv_star
#print axioms DKSW.IdeleIdealTransport.divisor_dyadic_sum_eq_zero_of_idelic
#print axioms DKSW.IdeleIdealTransport.divisor_awayTwo_sum_eq_zero_of_idelic

end Layer
end DKSW.IdeleIdealTransport
