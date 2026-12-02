import FullyMarkedOneReal
import DyadicNormalization
import ActualLayerIntegralNormalization

/-!
# Empty-finite/one-real normalization with the same integral representative

The source premise is arithmetic Fitting membership on the fully marked
infinite roster with the finite roster empty. The new archimedean induction
and placewise local transport produce the normalized member on the literal
one-real fundamental-cocycle square consumed downstream. Integrality is then
obtained from the proved exact normalization of that member, not from an
arbitrary coefficient-ring element.
-/

noncomputable section

namespace DKSW.OneRealPlace

open CategoryTheory IsDedekindDomain NumberField LinearMap
open New New.BrumerStark New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct NumberField.AdeleRing Pointwise BigOperators
  New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

section EmptyFiniteFiniteness

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] [IsTotallyComplex K]

/-- The arithmetic marked square with an empty finite roster is finitely
generated whenever the modulus is finite. This is the existing finite ray
class/lattice argument specialized without any extra finite-place premise. -/
theorem finite_emptyFinite_markedArchSquare
    (A : Finset (InfinitePlace K))
    (base : (∅ : Finset (FinPlace K)) ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (FinPlace K))
    (hA : ∀ (g : K ≃ₐ[F] K) v, v ∈ A → g • v ∈ A)
    (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)
    (hTfin : T.Finite) (i₀ : (∅ : Finset (FinPlace K)) ⊕ A) :
    Module.Finite ℤ (Nabla (markedArchSquare (∅ : Finset (FinPlace K)) base A T
      (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv)) hA hT)) := by
  exact finite_nabla_markedFiniteSquare (F := F) (K := K)
    (B := (∅ : Finset (FinPlace K))) (D := (∅ : Finset (FinPlace K)))
    A base T (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv)) hA hT
    (Finset.Subset.refl _) (by simp) hTfin i₀

end EmptyFiniteFiniteness

/-- Ordinary finite-generation is inherited by coefficient extension. Binding
this generic form once avoids a large typeclass search inside Nabla. -/
theorem finite_baseChange {R A' M : Type}
    [CommRing R] [CommRing A'] [Algebra R A']
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite A' (A' ⊗[R] M) := inferInstance

section ActualLayer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))

local notation "FB" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "G" => RibetLayerGroup 2 E b
local notation "c" => layerConjugation 2 E b
local notation "A" => minusGroupRing ℤ_[2] G c
local notation "w" => layerRealPlace (ℓ := 2) (E := E) b
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ
local notation "T" => finiteSmoothing H q

attribute [local instance] layerBaseAlgebra isGalois_layer_over_real ribetLayerCommGroup
local instance : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c
local instance : Fintype (archDecomposition FB w) := Fintype.ofFinite _

local notation "fullMarked" => markedArchSquare (∅ : Finset (FinPlace H))
  (oneRealBase w) Finset.univ T
  (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
  (fun _ _ _ ↦ Finset.mem_univ _) (finiteSmoothing_stable q)
local notation "oneMarked" => markedArchSquare (∅ : Finset (FinPlace H))
  (oneRealBase w) (archFiber FB w) T
  (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
  (archFiber_stable w) (finiteSmoothing_stable q)

/-- Finiteness of the literal smoothing modulus used by R32. -/
theorem finiteSmoothing_layer_finite : (finiteSmoothing H q).Finite := by
  rw [finiteSmoothing_layer (ℓ := 2) (E := E) b q]
  exact finite_layerPlacesAbove (ℓ := 2) b q

/-- On a totally real field, the archimedean roster has exactly `finrank ℚ F`
fibres, identifying R25's card exponent with R40/R47's literal exponent. -/
theorem card_infinitePlace_eq_finrank_maximalRealSubfield :
    Fintype.card (InfinitePlace FB) = Module.finrank ℚ FB := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, IsTotallyReal.finrank]

/-- Fitting equality from the fully marked infinite roster to the exact final
one-real fundamental-cocycle module, after dyadic-minus base change. -/
theorem fitt_dyadic_fullMarked_eq_oneRealFundamental_mul_two_pow
    [hfullZ : Module.Finite ℤ (Nabla fullMarked)]
    [hfullZG : Module.Finite ℤ[G] (Nabla fullMarked)]
    [hfundZ : Module.Finite ℤ[G] (Nabla (oneRealFundamentalSquare w q))]
    [hfullA : Module.Finite A (A ⊗[ℤ[G]] Nabla fullMarked)]
    [hfundA : Module.Finite A (A ⊗[ℤ[G]] Nabla (oneRealFundamentalSquare w q))] :
    New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla fullMarked) =
      New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla (oneRealFundamentalSquare w q)) *
        Ideal.span {(2 : A)} ^ (Module.finrank ℚ FB - 1) := by
  letI : Module.Finite ℤ[G] (Nabla fullMarked) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have honeZ : Module.Finite ℤ (Nabla oneMarked) :=
    finite_emptyFinite_markedArchSquare (F := FB) (K := H) (archFiber FB w)
      (oneRealBase w) T (archFiber_stable w) (finiteSmoothing_stable q)
      (finiteSmoothing_layer_finite b q)
      (Sum.inr ⟨w, by simp [archFiber]⟩)
  letI : Module.Finite ℤ (Nabla oneMarked) := honeZ
  letI : Module.Finite ℤ[G] (Nabla oneMarked) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  letI : Module.Finite ℤ[G] (Nabla fullMarked) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  letI : Module.Finite A (A ⊗[ℤ[G]] Nabla oneMarked) :=
    finite_baseChange (R := ℤ[G]) (A' := A) (M := Nabla oneMarked)
  have hscaleZ : New.Selmer.fitt ℤ[G] (Nabla fullMarked) =
      New.Selmer.fitt ℤ[G] (Nabla oneMarked) *
        Ideal.span {MonoidAlgebra.of ℤ G c - 1} ^
          (Fintype.card (InfinitePlace FB) - 1) :=
    fitt_emptyFinite_markedArchSquare_univ w (oneRealBase w) T
      (finiteSmoothing_stable q) (fun x y ↦ mul_comm x y) c
      (fun v ↦ stabilizer_inr_layer_eq_zpowers (E := E) b v) hfullZ
  have hscaleA : New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla fullMarked) =
      New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla oneMarked) *
        Ideal.span {(2 : A)} ^ (Fintype.card (InfinitePlace FB) - 1) := by
    have hbase : New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla fullMarked) =
        New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla oneMarked) *
          Ideal.span {algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G c - 1)} ^
            (Fintype.card (InfinitePlace FB) - 1) := by
      rw [New.Selmer.fitt_baseChange, New.Selmer.fitt_baseChange, hscaleZ,
        Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    have hc : algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G c - 1) = -2 := by
      rw [map_sub, map_one, DKSW.Normalization.algebraMap_layerConjugation_eq_neg]
      ring
    have hspan : Ideal.span {algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G c - 1)} =
        Ideal.span {(2 : A)} := by rw [hc, Ideal.span_singleton_neg]
    exact hbase.trans (congrArg
      (fun I : Ideal A ↦ New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla oneMarked) * I ^
        (Fintype.card (InfinitePlace FB) - 1)) hspan)
  have hmarked : New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla oneMarked) =
      New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla (oneRealFundamentalSquare w q)) :=
    fitt_baseChange_markedOneReal_eq_oneRealFundamental
      (fun x y ↦ mul_comm x y) w q
  rw [← card_infinitePlace_eq_finrank_maximalRealSubfield]
  exact hscaleA.trans (congrArg
    (fun I : Ideal A ↦ I * Ideal.span {(2 : A)} ^ (Fintype.card (InfinitePlace FB) - 1))
    hmarked)

/-- Normalize on R32's exact one-real/empty-finite module and keep the same
integral representative for its Fitting membership and equation (11). The
`fullMarked` premise is explicitly only the empty-finite branch; the still
missing covariant finite-roster deletion is not asserted here. -/
theorem exists_integral_normalized_oneRealFundamental_of_mem_fullMarked
    [hfullZ : Module.Finite ℤ (Nabla fullMarked)]
    [hfullZG : Module.Finite ℤ[G] (Nabla fullMarked)]
    [hfullA : Module.Finite A (A ⊗[ℤ[G]] Nabla fullMarked)]
    (hn : 2 ≤ Module.finrank ℚ FB) (θ : labels → ℤ)
    (hθodd : (1 + MonoidAlgebra.of ℤ G c) * inverseClassTheta (E := E) b θ = 0)
    (hθ : algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) ∈
      New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla fullMarked)) :
    ∃ δ : A, ∃ ε : MonoidAlgebra ℤ G,
      δ * (2 : A) ^ (Module.finrank ℚ FB - 1) =
        algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) ∧
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε) = δ ∧
      ((1 - MonoidAlgebra.of ℤ G c) * ε) *
        (2 : MonoidAlgebra ℤ G) ^ (Module.finrank ℚ FB - 2) =
          DKSW.ThetaDivisor.layerWord (E := E) b θ ∧
      ∃ hf : Module.Finite A (A ⊗[ℤ[G]] Nabla (oneRealFundamentalSquare w q)),
        haveI := hf
        algebraMap ℤ[G] A ε ∈
          New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla (oneRealFundamentalSquare w q)) := by
  letI : Module.Finite ℤ (Nabla fullMarked) := hfullZ
  have honeZ : Module.Finite ℤ (Nabla oneMarked) :=
    finite_emptyFinite_markedArchSquare (F := FB) (K := H) (archFiber FB w)
      (oneRealBase w) T (archFiber_stable w) (finiteSmoothing_stable q)
      (finiteSmoothing_layer_finite b q)
      (Sum.inr ⟨w, by simp [archFiber]⟩)
  letI : Module.Finite ℤ (Nabla oneMarked) := honeZ
  letI : Module.Finite ℤ[G] (Nabla fullMarked) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  letI : Module.Finite ℤ[G] (Nabla oneMarked) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  letI : Module.Finite ℤ[G] (Nabla (oneRealFundamentalSquare w q)) :=
    Module.Finite.equiv (oneRealMarkedFundamentalNablaEquiv w q)
  letI : Module.Finite A (A ⊗[ℤ[G]] Nabla fullMarked) :=
    finite_baseChange (R := ℤ[G]) (A' := A) (M := Nabla fullMarked)
  letI : Module.Finite A (A ⊗[ℤ[G]] Nabla (oneRealFundamentalSquare w q)) :=
    finite_baseChange (R := ℤ[G]) (A' := A) (M := Nabla (oneRealFundamentalSquare w q))
  have hscale := fitt_dyadic_fullMarked_eq_oneRealFundamental_mul_two_pow b q
  have hθ' : algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) ∈
      New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla (oneRealFundamentalSquare w q)) *
        Ideal.span {(2 : A)} ^ (Module.finrank ℚ FB - 1) := by rwa [← hscale]
  obtain ⟨δ, hδfund, hδ⟩ := Ideal.mem_mul_span_singleton.mp (by
    rw [Ideal.span_singleton_pow] at hθ'
    exact hθ')
  obtain ⟨ε, hε, hnormalize⟩ :=
    DKSW.IntegralLift.ActualLayer.exists_exact_layerWord_normalization_of_dyadic
      b hn θ hθodd δ hδ
  refine ⟨δ, ε, hδ, hε, hnormalize, inferInstance, ?_⟩
  change minusGroupRingMap (Int.castRingHom ℤ_[2]) c
    (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε) ∈
      New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla (oneRealFundamentalSquare w q))
  rwa [hε]

#print axioms DKSW.OneRealPlace.finite_emptyFinite_markedArchSquare
#print axioms DKSW.OneRealPlace.finiteSmoothing_layer_finite
#print axioms DKSW.OneRealPlace.card_infinitePlace_eq_finrank_maximalRealSubfield
#print axioms DKSW.OneRealPlace.fitt_dyadic_fullMarked_eq_oneRealFundamental_mul_two_pow
#print axioms DKSW.OneRealPlace.exists_integral_normalized_oneRealFundamental_of_mem_fullMarked

end ActualLayer
end DKSW.OneRealPlace
