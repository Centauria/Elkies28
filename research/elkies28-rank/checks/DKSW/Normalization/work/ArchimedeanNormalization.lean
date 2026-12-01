import New.Congruences.FirstOrder.RitterWeissArchJoinLayer
import DyadicNormalization

/-!
# Actual archimedean normalization of a dyadic Fitting member

This instantiates the abstract factor extraction on the genuine marked and
unmarked Ritter--Weiss cones.  It does not assert the raw Fitting membership:
that membership is the additional Ribet input `hθ`.  The conclusion is an
actual element of the unmarked Fitting ideal whose `2^r` multiple is the
literal inverse-class Stickelberger word.
-/

noncomputable section

open scoped MonoidAlgebra BigOperators TensorProduct Pointwise Classical New.OddPart.RitterWeiss.Tate.DiscreteCoefficients NumberField.AdeleRing
open New NumberField New.BrumerStark

namespace DKSW.Normalization

open New.Selmer

/-- Base change of a Fitting-product by a scalar power, as in the source's
archimedean-join proof. -/
private theorem fitt_baseChange_mul_pow {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (x : R) (n : ℕ) (h : fitt R M = fitt R N * Ideal.span {x} ^ n) :
    fitt R' (R' ⊗[R] M) = fitt R' (R' ⊗[R] N) *
      Ideal.span {algebraMap R R' x} ^ n := by
  rw [fitt_baseChange, fitt_baseChange, h, Ideal.map_mul, Ideal.map_pow, Ideal.map_span,
    Set.image_singleton]

section ActualLayer

open New.OddPart New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
attribute [local instance] layerRosterDyadicPrime layerRosterBaseAlgebra
local notation "realBase" => (maximalRealSubfield E)
local instance (b : ℕ) : IsGalois realBase (layerField 2 E b) :=
  isGalois_layer_over_real (ℓ := 2) (E := E) b
attribute [local instance] layerRosterCommGroup
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
attribute [local instance] layerRosterStabilizerFinite layerRosterTateAdd layerRosterTateModule
attribute [local instance] layerRosterUnitAdd layerRosterUnitModule

variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))



local notation "H" => (layerField 2 E b)
local notation "G" => (H ≃ₐ[realBase] H)
local notation "c" => (layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true)
local notation "A" => (minusGroupRing ℤ_[2] G c)
local instance : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c
local notation "dyadic" => (dyadicPlaces (E := E) b)
local notation "allArch" => (Finset.univ : Finset (InfinitePlace H))
local notation "noArch" => (∅ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b)
  (Finset.mem_univ _) : allArch) : dyadic ⊕ allArch)
local notation "smoothing" => (layerPlacesAbove 2 E b q)
local notation "labels" => ((ZMod (2 ^ b))ˣ × ℤˣ)
local notation "word(" θ ")" =>
  (∑ s : G, θ (Subtype.val (layerLabelEquiv (ℓ := 2) b s))⁻¹ • MonoidAlgebra.of ℤ G s)
local notation "unmarked" => (markedArchSquare dyadic i₀ noArch smoothing
  (dyadicPlaces_stable (E := E) b) (layerNoArch_stable (E := E) b)
  (layerSmoothing_stable (E := E) b q))
local notation "marked" => (markedArchSquare dyadic i₀ allArch smoothing
  (dyadicPlaces_stable (E := E) b) (layerAllArch_stable (E := E) b)
  (layerSmoothing_stable (E := E) b q))

private abbrev archUpper (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') :=
  let w := markedArchPlace dyadic i₀ A' j
  (Rep.ind (MulAction.stabilizer G w).subtype
    (Rep.of (action (localFundamentalCocycle realBase w)))).ρ.asModule

private abbrev archLower (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') :=
  let w := markedArchPlace dyadic i₀ A' j
  (Rep.ind (MulAction.stabilizer G w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer G w)))).ρ.asModule

private local instance archUpperAdd (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') : AddCommGroup (archUpper b A' j) :=
  inferInstance
private local instance archUpperModule (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') : Module ℤ[G] (archUpper b A' j) :=
  inferInstance
private local instance archLowerAdd (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') : AddCommGroup (archLower b A' j) :=
  inferInstance
private local instance archLowerModule (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') : Module ℤ[G] (archLower b A' j) :=
  inferInstance

/-- The real archimedean Fitting-product, after base change to the actual
minus ring. -/
theorem fitt_marked_eq_unmarked_mul_two_pow (hq : (2 : 𝓞 realBase) ∉ (q.asIdeal : Ideal (𝓞 realBase)))
    [Module.Finite ℤ[G] (Nabla unmarked)] [Module.Finite ℤ[G] (Nabla marked)] :
    fitt A (A ⊗[ℤ[G]] Nabla marked) = fitt A (A ⊗[ℤ[G]] Nabla unmarked) *
      Ideal.span {(2 : A)} ^ Fintype.card (InfinitePlace realBase) := by
  have hbase := fitt_baseChange_mul_pow (R := ℤ[G]) (R' := A)
    (M := Nabla marked) (N := Nabla unmarked) (MonoidAlgebra.of ℤ G c - 1)
    (Fintype.card (InfinitePlace realBase)) (fitt_layer_markedArch_univ (E := E) b q hq)
  have hc : algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G c - 1) = -2 := by
    rw [map_sub, map_one, algebraMap_layerConjugation_eq_neg]
    ring
  have hspan : Ideal.span {algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G c - 1)} =
      Ideal.span {(2 : A)} := by rw [hc, Ideal.span_singleton_neg]
  exact hbase.trans (congrArg
    (fun I : Ideal A ↦ fitt A (A ⊗[ℤ[G]] Nabla unmarked) * I ^ Fintype.card (InfinitePlace realBase))
    hspan)

/-- Exact normalized factor on the actual unmarked cone.  If a raw smoothed
word lies in the all-real-marked Fitting ideal, then there is a genuine `δ` in
the unmarked Fitting ideal with `δ * 2^r = inverseClassTheta θ`. -/
theorem exists_unmarked_normalized_of_mem_marked (hq : (2 : 𝓞 realBase) ∉ (q.asIdeal : Ideal (𝓞 realBase)))
    [Module.Finite ℤ[G] (Nabla unmarked)] [Module.Finite ℤ[G] (Nabla marked)]
    (θ : labels → ℤ)
    (hθ : algebraMap ℤ[G] A word(θ) ∈ fitt A (A ⊗[ℤ[G]] Nabla marked)) :
    ∃ δ : A, δ ∈ fitt A (A ⊗[ℤ[G]] Nabla unmarked) ∧
      δ * (2 : A) ^ Fintype.card (InfinitePlace realBase) =
      algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) := by
  rw [inverseClassTheta_eq_sum_galois]
  exact exists_normalized_of_fitt_mul_two_pow
    (M := A ⊗[ℤ[G]] Nabla marked) (N := A ⊗[ℤ[G]] Nabla unmarked)
    (Fintype.card (InfinitePlace realBase)) (algebraMap ℤ[G] A word(θ))
    (fitt_marked_eq_unmarked_mul_two_pow b q hq) hθ

/-- The resulting normalized factor annihilates every element of the genuine
unmarked cone; its scalar multiple is the literal raw inverse-class word. -/
theorem exists_unmarked_normalized_annihilator_of_mem_marked
    (hq : (2 : 𝓞 realBase) ∉ (q.asIdeal : Ideal (𝓞 realBase)))
    [Module.Finite ℤ[G] (Nabla unmarked)] [Module.Finite ℤ[G] (Nabla marked)]
    (θ : labels → ℤ)
    (hθ : algebraMap ℤ[G] A word(θ) ∈ fitt A (A ⊗[ℤ[G]] Nabla marked)) :
    ∃ δ : A, δ * (2 : A) ^ Fintype.card (InfinitePlace realBase) =
      algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) ∧
      ∀ x : A ⊗[ℤ[G]] Nabla unmarked, δ • x = 0 := by
  rw [inverseClassTheta_eq_sum_galois]
  exact normalized_smul_eq_zero_of_fitt_mul_two_pow
    (M := A ⊗[ℤ[G]] Nabla marked) (N := A ⊗[ℤ[G]] Nabla unmarked)
    (Fintype.card (InfinitePlace realBase)) (algebraMap ℤ[G] A word(θ))
    (fitt_marked_eq_unmarked_mul_two_pow b q hq) hθ

/-- One real fibre of the base is marked, the others are not. -/
local notation "oneArch(" v ")" => (archFiber realBase v)
local notation "oneStable(" v ")" => (archFiber_stable v)
local notation "oneMarked(" v ")" => (markedArchSquare dyadic i₀ oneArch(v) smoothing
  (dyadicPlaces_stable (E := E) b) oneStable(v) (layerSmoothing_stable (E := E) b q))
local notation "topMarked(" v "," vs ")" => (markedArchSquare dyadic i₀
  (archUnion realBase oneArch(v) vs) smoothing (dyadicPlaces_stable (E := E) b)
  (archUnion_stable vs oneArch(v) oneStable(v)) (layerSmoothing_stable (E := E) b q))

/-- Fitting-product with exactly one real fibre marked.  The list `vs`
covers the complementary fibres.  Adding `v` to that list makes the source's
length formula show `vs.length = n-1`, with no truncated-subtraction guess. -/
theorem fitt_marked_eq_oneMarked_mul_two_pow_of_cover
    (v : InfinitePlace H) (hq : (2 : 𝓞 realBase) ∉ (q.asIdeal : Ideal (𝓞 realBase)))
    (vs : List (InfinitePlace H))
    (hd : FibersDisjoint realBase oneArch(v) vs)
    (hu : archUnion realBase oneArch(v) vs = Finset.univ)
    [Module.Finite ℤ[G] (Nabla oneMarked(v))]
    [Module.Finite ℤ[G] (Nabla marked)] :
    fitt A (A ⊗[ℤ[G]] Nabla marked) = fitt A (A ⊗[ℤ[G]] Nabla oneMarked(v)) *
      Ideal.span {(2 : A)} ^ (Fintype.card (InfinitePlace realBase) - 1) := by
  have hfinTop : Module.Finite ℤ (Nabla topMarked(v,vs)) :=
    finite_markedArchSquare_congr dyadic i₀ smoothing (dyadicPlaces_stable (E := E) b)
      (layerSmoothing_stable (E := E) b q) hu.symm (layerAllArch_stable (E := E) b)
      (archUnion_stable vs oneArch(v) oneStable(v)) (finite_layer_markedArch_univ (E := E) b q hq)
  letI : Module.Finite ℤ[G] (Nabla topMarked(v,vs)) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  obtain ⟨w, hw⟩ := New.FinPlace.exists_natCast_mem H 2
  let v₀ : dyadic := ⟨w, by simpa [dyadicPlaces] using hw⟩
  have key := fitt_markedArchSquare_archUnion dyadic i₀ smoothing
    (dyadicPlaces_stable (E := E) b) (layerSmoothing_stable (E := E) b q)
    (fun x y ↦ mul_comm x y) c (fun w ↦ stabilizer_inr_layer_eq_zpowers (E := E) b w)
    v₀ vs oneArch(v) oneStable(v) hd hfinTop
  have htop : fitt ℤ[G] (Nabla marked) = fitt ℤ[G] (Nabla topMarked(v,vs)) :=
    fitt_markedArchSquare_congr dyadic i₀ smoothing (dyadicPlaces_stable (E := E) b)
      (layerSmoothing_stable (E := E) b q) (fun x y ↦ mul_comm x y) hu.symm
      (layerAllArch_stable (E := E) b) (archUnion_stable vs oneArch(v) oneStable(v))
  have hd0 : FibersDisjoint realBase noArch (v :: vs) := by
    refine ⟨Finset.disjoint_empty_left _, ?_⟩
    simpa only [Finset.empty_union] using hd
  have hu0 : archUnion realBase noArch (v :: vs) = Finset.univ := by
    simpa only [archUnion, Finset.empty_union] using hu
  have hlen := length_eq_card_of_archUnion_eq_univ (F := realBase) (v :: vs) hd0 hu0
  have hlen' : vs.length = Fintype.card (InfinitePlace realBase) - 1 := by
    simp only [List.length_cons] at hlen
    omega
  have hfitt : fitt ℤ[G] (Nabla marked) = fitt ℤ[G] (Nabla oneMarked(v)) *
      Ideal.span {MonoidAlgebra.of ℤ G c - 1} ^ (Fintype.card (InfinitePlace realBase) - 1) := by
    calc
      fitt ℤ[G] (Nabla marked) = fitt ℤ[G] (Nabla topMarked(v,vs)) := htop
      _ = fitt ℤ[G] (Nabla oneMarked(v)) *
          Ideal.span {MonoidAlgebra.of ℤ G c - 1} ^ vs.length := key
      _ = fitt ℤ[G] (Nabla oneMarked(v)) *
          Ideal.span {MonoidAlgebra.of ℤ G c - 1} ^
            (Fintype.card (InfinitePlace realBase) - 1) := by rw [hlen']
  have hbase := fitt_baseChange_mul_pow (R := ℤ[G]) (R' := A)
    (M := Nabla marked) (N := Nabla oneMarked(v)) (MonoidAlgebra.of ℤ G c - 1)
    (Fintype.card (InfinitePlace realBase) - 1) hfitt
  have hc : algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G c - 1) = -2 := by
    rw [map_sub, map_one, algebraMap_layerConjugation_eq_neg]
    ring
  have hspan : Ideal.span {algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G c - 1)} =
      Ideal.span {(2 : A)} := by rw [hc, Ideal.span_singleton_neg]
  exact hbase.trans (congrArg
    (fun I : Ideal A ↦ fitt A (A ⊗[ℤ[G]] Nabla oneMarked(v)) *
      I ^ (Fintype.card (InfinitePlace realBase) - 1)) hspan)

/-- The normalized `Θ/2^(n-1)` factor on the cone with one marked real
fibre, obtained from a raw Fitting member on the fully marked cone. -/
theorem exists_oneMarked_normalized_of_mem_marked_of_cover
    (v : InfinitePlace H) (hq : (2 : 𝓞 realBase) ∉ (q.asIdeal : Ideal (𝓞 realBase)))
    (vs : List (InfinitePlace H))
    (hd : FibersDisjoint realBase oneArch(v) vs)
    (hu : archUnion realBase oneArch(v) vs = Finset.univ)
    [Module.Finite ℤ[G] (Nabla oneMarked(v))]
    [Module.Finite ℤ[G] (Nabla marked)]
    (θ : labels → ℤ)
    (hθ : algebraMap ℤ[G] A word(θ) ∈ fitt A (A ⊗[ℤ[G]] Nabla marked)) :
    ∃ δ : A, δ ∈ fitt A (A ⊗[ℤ[G]] Nabla oneMarked(v)) ∧
      δ * (2 : A) ^ (Fintype.card (InfinitePlace realBase) - 1) =
      algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) := by
  rw [inverseClassTheta_eq_sum_galois]
  exact exists_normalized_of_fitt_mul_two_pow
    (M := A ⊗[ℤ[G]] Nabla marked) (N := A ⊗[ℤ[G]] Nabla oneMarked(v))
    (Fintype.card (InfinitePlace realBase) - 1) (algebraMap ℤ[G] A word(θ))
    (fitt_marked_eq_oneMarked_mul_two_pow_of_cover b q v hq vs hd hu) hθ

/-- Package the complementary-fibre choice.  The only residual premise is
raw Fitting membership on the fully marked cone; normalization itself is
complete and yields the exponent `n-1` on an actual one-marked-fibre cone. -/
theorem exists_oneMarked_normalized_of_mem_marked
    (v : InfinitePlace H) (hq : (2 : 𝓞 realBase) ∉ (q.asIdeal : Ideal (𝓞 realBase)))
    [Module.Finite ℤ[G] (Nabla marked)]
    (θ : labels → ℤ)
    (hθ : algebraMap ℤ[G] A word(θ) ∈ fitt A (A ⊗[ℤ[G]] Nabla marked)) :
    ∃ hf : Module.Finite ℤ[G] (Nabla oneMarked(v)), haveI := hf
      ∃ δ : A, δ ∈ fitt A (A ⊗[ℤ[G]] Nabla oneMarked(v)) ∧
        δ * (2 : A) ^ (Fintype.card (InfinitePlace realBase) - 1) =
        algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) := by
  have hA : ∀ w ∈ oneArch(v), archFiber realBase w ⊆ oneArch(v) := by
    intro w hw
    exact archFiber_subset_of_mem hw
  obtain ⟨vs, hd, hu⟩ := exists_fiber_list (F := realBase) _ oneArch(v) rfl hA
  have hfinTop : Module.Finite ℤ (Nabla topMarked(v,vs)) :=
    finite_markedArchSquare_congr dyadic i₀ smoothing (dyadicPlaces_stable (E := E) b)
      (layerSmoothing_stable (E := E) b q) hu.symm (layerAllArch_stable (E := E) b)
      (archUnion_stable vs oneArch(v) oneStable(v)) (finite_layer_markedArch_univ (E := E) b q hq)
  have hfinOne : Module.Finite ℤ (Nabla oneMarked(v)) :=
    finite_markedArchSquare_of_archUnion dyadic i₀ smoothing (dyadicPlaces_stable (E := E) b)
      (layerSmoothing_stable (E := E) b q) (fun x y ↦ mul_comm x y) vs oneArch(v)
      oneStable(v) hd hfinTop
  let hf : Module.Finite ℤ[G] (Nabla oneMarked(v)) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  refine ⟨hf, ?_⟩
  letI := hf
  exact exists_oneMarked_normalized_of_mem_marked_of_cover b q v hq vs hd hu θ hθ

#print axioms DKSW.Normalization.fitt_marked_eq_oneMarked_mul_two_pow_of_cover
#print axioms DKSW.Normalization.exists_oneMarked_normalized_of_mem_marked_of_cover
#print axioms DKSW.Normalization.exists_oneMarked_normalized_of_mem_marked

end ActualLayer

end DKSW.Normalization

#print axioms DKSW.Normalization.fitt_marked_eq_unmarked_mul_two_pow
#print axioms DKSW.Normalization.exists_unmarked_normalized_of_mem_marked
#print axioms DKSW.Normalization.exists_unmarked_normalized_annihilator_of_mem_marked
