import SelectedNablaPrelude
import New.Congruences.BrumerStark.RibetNablaFitting

/-!
# A selected `N, κ` producer for the dyadic marked-empty Fitting equality

The ordinary-congruence theorem is instantiated on the literal arithmetic Tate
square whose length is computed by the analytic class-number comparison.  The
only target ideal used for `N` is the span of that same analytic Stickelberger
representative.  All Artin, local-snake, ordinary-reading and presentation data
remain explicit hypotheses.
-/

noncomputable section

open IsDedekindDomain NumberField Set Subgroup Units QuotientGroup
open scoped Classical Pointwise MonoidAlgebra TensorProduct
  New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

namespace New.BrumerStark

open LinearMap TensorProduct New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open scoped DiscreteCoefficients

section SelectedMarkedEmptyOrdinary

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
attribute [local instance] layerRosterDyadicPrime layerRosterBaseAlgebra
variable (b : ℕ)
local notation "realBase" => maximalRealSubfield E
local notation "H" => New.OddPart.layerField 2 E b
local notation "GalH" => H ≃ₐ[realBase] H
local notation "conj" => layerAction (ℓ := 2) (E := E) b (1 : Gal(New.Ω / E)) true
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "allArch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b)
  (Finset.mem_univ _) : allArch) : dyadic ⊕ allArch)
private local instance instSelectedOrdinaryIsGalois : IsGalois realBase H :=
  isGalois_layer_over_real (ℓ := 2) (E := E) b
attribute [local instance] layerRosterCommGroup
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
local notation "A" => minusGroupRing ℤ_[2] GalH conj
private local instance instSelectedOrdinaryMinusAlg : Algebra ℤ[GalH] A :=
  minusScalarAlgebra ℤ_[2] conj

omit [IsCMField E] in
private lemma selectedOrdinaryLayerEmptyFin_stable (g : GalH) (w : New.FinPlace H)
    (hw : w ∈ (∅ : Finset (New.FinPlace H))) :
    g • w ∈ (∅ : Finset (New.FinPlace H)) :=
  absurd hw (Finset.notMem_empty w)

local notation "markedEmpty(" q ")" =>
  markedFiniteSquare (F := realBase) (B := ∅) (D := dyadic) allArch i₀
    (New.OddPart.layerPlacesAbove 2 E b q)
    (selectedOrdinaryLayerEmptyFin_stable (E := E) b) (fun _ _ _ ↦ Finset.mem_univ _)
    (layerSmoothing_stable (E := E) b q) (Finset.empty_subset dyadic)

/-- On the canonical dyadic marked-empty square, a genuine `N, κ` ordinary
Ribet input bounds the source Fitting ideal by the analytic representative.
The exact analytic length comparison then upgrades this inclusion to equality.
This is Theorem 2.14's module-level assembly, not an assumption of its source
inclusion and not the supported-character determinant argument. -/
theorem dyadic_fitt_markedEmpty_eq_span_of_ordinary_congruence
    (prime : New.FinPlace realBase)
    {η : Ideal (𝓞 realBase) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ prime.asIdeal →
      Module.finrank ℚ realBase + 1 < r)
    (θ_empty : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ)
    (hθ_eval :
      let U := layerPlusSubgroup 2 E b
      let c := layerPlusConj 2 E b
      let _ : Finite (Gal(New.Ω / realBase) ⧸ U.toSubgroup) :=
        U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
      let _ : Fintype (Gal(New.Ω / realBase) ⧸ U.toSubgroup) := Fintype.ofFinite _
      ∀ (ψ : (Gal(New.Ω / realBase) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / realBase) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ_empty (layerPlusEmb 2 E b g) : ℂ)) =
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)
    {N T K W J G Q ι : Type}
    [CommRing T] [CommRing K] [CommRing W]
    [Algebra A T] [Algebra A K] [Algebra A W]
    [AddCommGroup N] [Module A N]
    [Group G] [CommGroup Q]
    [Algebra ℤ[Q] ℤ[GalH]] [Algebra.IsEpi ℤ[Q] ℤ[GalH]]
    [Module ℤ[GalH] N] [IsScalarTower ℤ[GalH] A N]
    [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J]
    (π : G →* Q) (hπ : Function.Surjective π)
    (χ : G →* ℤ[GalH]ˣ)
    (hχ : ∀ g, algebraMap ℤ[Q] ℤ[GalH] (MonoidAlgebra.of ℤ Q (π g)) = (χ g : ℤ[GalH]))
    (D : ι → Subgroup G) (κ : G → N) (lines : ι → N)
    (hk : ∀ g h, κ (g * h) = κ g + (χ g : ℤ[GalH]) • κ h)
    (τ : G) (hτ : κ τ = 0)
    (w : ℤ[GalH]ˣ) (hw : (χ τ : ℤ[GalH]) - 1 = w)
    (hloc : ∀ v, ∀ g : D v,
      κ g.val = (χ g.val : ℤ[GalH]) • (-lines v) - (-lines v))
    (hgen : Submodule.span A (Set.range κ ∪ Set.range lines) = ⊤)
    (places : ker (onCokernels (markedEmpty(prime))) ≃ₗ[ℤ[GalH]]
      (∀ v, ℤ[GalH] ⧸ ERH.DKRibet.placeIdeal χ D v))
    (rec : π.ker →* Multiplicative
      (ker (markedEmpty(prime)).glob ⧸ LinearMap.range (onKernels (markedEmpty(prime)))))
    (hartin : Function.Surjective rec)
    (heq : ∀ g n, (rec (ERH.DKRibet.kernelConjugate π g n)).toAdd =
      (χ g : ℤ[GalH]) • (rec n).toAdd)
    (hunr : ∀ n ∈ rec.ker, κ n.val = 0)
    (lift : ι → Nabla (markedEmpty(prime)))
    (hlift : ∀ v, places (placeProjection (markedEmpty(prime)) (lift v)) = Pi.single v 1)
    (hsnake : ∀ v, ∀ g : D v,
      classInclusion (markedEmpty(prime))
          (rec (ERH.DKRibet.kernelCommutator π τ g.val)⁻¹).toAdd =
        (-(w : ℤ[GalH])) • (((χ g.val : ℤ[GalH]) - 1) • lift v))
    [Module.Finite A (A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime)))]
    (φ : T →ₐ[A] W) (jK : T →ₐ[A] K)
    (loss : Set K) (precision : Ideal A) (u a : J → T) (z : J → K)
    (hφ : ∀ j, φ (a j) = φ (u j)) (hK : Function.Injective jK)
    (hz : ∀ x : K, (∀ j, x * z j = 0) → x = 0)
    (hp : precision ≤
      Ideal.span {algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)})
    (hc : ∀ y : A, φ (∏ j, u j) * algebraMap A W y = 0 →
      y ∈ Ideal.span {algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)})
    (hloss : ∀ x ∈ loss, ∃ (j : J) (c : T) (e : A),
      e ∈ precision ∧ φ c = φ (u j) * algebraMap A W e ∧ x = jK c * z j)
    (cols : J → N) (hcols : Submodule.span A (Set.range cols) = ⊤)
    (read : N →ₗ[A] (K ⧸ Submodule.span A loss))
    (hread : ∀ j, read (cols j) = (Submodule.span A loss).mkQ (jK (a j) * z j))
    {n : ℕ} (generators : Fin n → A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime)))
    (hgenerators : Submodule.span A (Set.range generators) = ⊤)
    (A_mat : Matrix (Fin n) (Fin n) A)
    (hA : New.Selmer.relations A generators =
      Submodule.span A (Set.range fun i : Fin n ↦ A_mat i)) :
    New.Selmer.fitt A (A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime))) =
      Ideal.span {algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)} := by
  apply dyadic_fitt_markedEmpty_eq_span_of_le b prime hη hηq hchar θ_empty hθ_eval
    generators hgenerators A_mat hA
  exact ERH.DKRibet.fitt_nabla_le_of_ordinary_congruence
    (R := A) (S := ℤ[GalH]) (P := markedEmpty(prime))
    (T := T) (K := K) (W := W) (J := J) (V := N) (G := G) (Q := Q) (ι := ι)
    π hπ χ hχ D κ lines hk τ hτ w hw hloc hgen places rec hartin heq hunr
    lift hlift hsnake φ jK loss precision
    (Ideal.span {algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)})
    u a z hφ hK hz hp hc hloss cols hcols read hread

end SelectedMarkedEmptyOrdinary
end New.BrumerStark

#print axioms New.BrumerStark.dyadic_fitt_markedEmpty_eq_span_of_ordinary_congruence
