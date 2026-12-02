import GeneralFComparison

/-!
# The literal cyclotomic-layer pullback and its general-base reading

The first coordinate of `layerPlusHom` is the rational cyclotomic character.
Consequently the character on `RibetLayerQuotient` obtained from the first
coordinate of `layerPlusEmb` pulls back to restriction of the rational
cyclotomic character to the maximal real subfield.  This comparison uses no
surjectivity hypothesis.

We then rewrite the literal `layerEulerReading` on that character.  Its
smoothing factor over a rational prime carries the genuine residue-degree
power.  The dyadic depletion product is kept on the full fibre above two; no
incorrect identification with the one-place rational depletion is made.
-/

noncomputable section

namespace DKSW.GeneralFComparison

open New New.OddPart NumberField
open New.OddPart.SelmerLayer New.BrumerStark
open scoped Pointwise BigOperators

section LayerCharacter

variable (ℓ : ℕ) [ThePrime ℓ]
variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] (b : ℕ)

private local instance neZero_prime_pow : NeZero (ℓ ^ b) :=
  ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩

local notation "F" => maximalRealSubfield E
local notation "Q" => RibetLayerQuotient ℓ E b

/-- Read a residue character on the first coordinate of the actual signed
layer quotient.  The second (`Bool`/sign) coordinate is deliberately absent. -/
def layerCyclotomicQuotientCharacter
    (ψ : (ZMod (ℓ ^ b))ˣ →* Multiplicative QZ) : Q →* Multiplicative QZ :=
  ψ.comp ((MonoidHom.fst (ZMod (ℓ ^ b))ˣ ℤˣ).comp (layerPlusEmb ℓ E b))

@[simp] lemma layerCyclotomicQuotientCharacter_apply
    (ψ : (ZMod (ℓ ^ b))ˣ →* Multiplicative QZ) (g : Q) :
    layerCyclotomicQuotientCharacter ℓ E b ψ g = ψ (layerPlusEmb ℓ E b g).1 := rfl

/-- The complex weight used in old m5's complete orbit sum is exactly the
complex value of this literal quotient character. -/
lemma qzToComplex_layerCyclotomicQuotientCharacter
    (ψ : (ZMod (ℓ ^ b))ˣ →* Multiplicative QZ) (g : Q) :
    qzToComplex (layerCyclotomicQuotientCharacter ℓ E b ψ g) =
      cyclotomicDirichletCharacter ψ
        (((layerPlusEmb ℓ E b g).1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) := by
  rw [layerCyclotomicQuotientCharacter_apply,
    cyclotomicDirichletCharacter_apply_unit]

/-- The sign coordinate does not change the residue-character formula at
complex conjugation: its first coordinate is `-1`. -/
@[simp] lemma layerCyclotomicQuotientCharacter_conj
    (ψ : (ZMod (ℓ ^ b))ˣ →* Multiplicative QZ) :
    layerCyclotomicQuotientCharacter ℓ E b ψ (layerPlusConj ℓ E b) = ψ (-1) := by
  change ψ ((layerPlusEmb ℓ E b (QuotientGroup.mk (New.Selmer.conjPlus E))).1) = _
  rw [layerPlusEmb_mk, layerPlusHom_conjPlus]

/-- R46's oddness hypothesis is precisely oddness of the literal quotient
character at its distinguished complex conjugation. -/
theorem layerCyclotomicQuotientCharacter_odd
    (ψ : (ZMod (ℓ ^ b))ˣ →* Multiplicative QZ)
    (hodd : (cyclotomicDirichletCharacter ψ).Odd) :
    layerCyclotomicQuotientCharacter ℓ E b ψ (layerPlusConj ℓ E b) ≠ 1 := by
  rw [layerCyclotomicQuotientCharacter_conj]
  intro hone
  have hval := congrArg (fun u : Multiplicative QZ ↦ (qzToComplex u : ℂ)) hone
  rw [(cyclotomicDirichletCharacter_odd_iff ψ).1 hodd] at hval
  norm_num at hval

/-- **The actual general-`F` character dictionary.**  The pullback from the
literal layer quotient is restriction of R46's rational cyclotomic character.
No full cyclotomic surjectivity is needed. -/
theorem pullbackQZChar_layerCyclotomicQuotientCharacter
    (ψ : (ZMod (ℓ ^ b))ˣ →* Multiplicative QZ) :
    pullbackQZChar (layerPlusSubgroup ℓ E b)
        (layerCyclotomicQuotientCharacter ℓ E b ψ) =
      restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ) := by
  apply Subtype.ext
  funext σ
  change (ψ ((layerPlusEmb ℓ E b (QuotientGroup.mk σ)).1)).toAdd =
    (ψ (cyclotomicCharMod Ω (ℓ ^ b) (AlgEquiv.restrictScalarsHom ℚ σ))).toAdd
  rw [layerPlusEmb_mk]
  change (ψ (cyclotomicCharMod Ω (ℓ ^ b) σ)).toAdd =
    (ψ (cyclotomicCharMod Ω (ℓ ^ b) (AlgEquiv.restrictScalarsHom ℚ σ))).toAdd
  have hc : cyclotomicCharMod Ω (ℓ ^ b) σ =
      cyclotomicCharMod Ω (ℓ ^ b) (AlgEquiv.restrictScalarsHom ℚ σ) := by
    apply cyclotomicCharMod_eq_of_equivariant (j := RingHom.id Ω)
    intro x
    rfl
  rw [hc]

/-- The literal analytic character of the layer has the precise general-base
Artin--Hecke value of the restricted rational character, at every ideal. -/
theorem artinHeckeChar_layerCyclotomicQuotientCharacter
    (ψ : (ZMod (ℓ ^ b))ˣ →* Multiplicative QZ) (I : Ideal (𝓞 F)) :
    QZChar.artinHeckeChar
        (pullbackQZChar (layerPlusSubgroup ℓ E b)
          (layerCyclotomicQuotientCharacter ℓ E b ψ)) I =
      QZChar.artinHeckeChar
        (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) I := by
  rw [pullbackQZChar_layerCyclotomicQuotientCharacter]

/-- The primitive Artin values agree with those of the restricted rational
character.  This is not an assertion that the latter equal the values over
`ℚ`: general base change involves additional twists. -/
theorem artinHeckeL_layerCyclotomicQuotientCharacter
    (ψ : (ZMod (ℓ ^ b))ˣ →* Multiplicative QZ) (s : ℂ) :
    QZChar.artinHeckeL
        (pullbackQZChar (layerPlusSubgroup ℓ E b)
          (layerCyclotomicQuotientCharacter ℓ E b ψ)) s =
      QZChar.artinHeckeL
        (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) s := by
  rw [pullbackQZChar_layerCyclotomicQuotientCharacter]

/-- Expanded literal `layerEulerReading` for the residue character. -/
theorem layerEulerReading_layerCyclotomicQuotientCharacter
    (q : FinPlace F) (S : Finset (FinPlace F))
    (ψ : (ZMod (ℓ ^ b))ˣ →* Multiplicative QZ) :
    layerEulerReading ℓ E b q S (layerCyclotomicQuotientCharacter ℓ E b ψ) =
      (1 - QZChar.artinHeckeChar
          (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) q.asIdeal *
        (q.q : ℂ)) *
      (∏ v ∈ S, (1 - QZChar.artinHeckeChar
        (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) v.asIdeal)) *
      QZChar.artinHeckeL
        (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) 0 := by
  rw [layerEulerReading, pullbackQZChar_layerCyclotomicQuotientCharacter]

/-- At a smoothing place over a good rational prime, the literal layer
smoothing factor is the norm-powered Dirichlet factor, with the actual
relative inertia degree. -/
theorem layerCyclotomic_smoothingFactor_above_ratPlace (b q : ℕ)
    (hqprime : q.Prime) (ψ : (ZMod (ℓ ^ b))ˣ →* Multiplicative QZ)
    (hqM : q.Coprime (ℓ ^ b)) (w : FinPlace F) (hw : w.below ℚ = ratPlace hqprime) :
    1 - QZChar.artinHeckeChar
        (pullbackQZChar (layerPlusSubgroup ℓ E b)
          (layerCyclotomicQuotientCharacter ℓ E b ψ)) w.asIdeal * (w.q : ℂ) =
      1 - (cyclotomicDirichletCharacter ψ (q : ZMod (ℓ ^ b))) ^
        w.asIdeal.inertiaDeg (𝓞 ℚ) * (q : ℂ) ^ w.asIdeal.inertiaDeg (𝓞 ℚ) := by
  rw [pullbackQZChar_layerCyclotomicQuotientCharacter]
  exact one_sub_restrictCyclotomic_mul_q_realBase_above_ratPlace
    E hqprime ψ hqM w hw

/-- Fully expanded general-`F` reading at a rational smoothing prime.  The
ramified depletion product is intentionally left as the genuine full product. -/
theorem layerEulerReading_layerCyclotomic_above_ratPlace (b q : ℕ)
    (hqprime : q.Prime) (ψ : (ZMod (ℓ ^ b))ˣ →* Multiplicative QZ)
    (hqM : q.Coprime (ℓ ^ b)) (w : FinPlace F) (hw : w.below ℚ = ratPlace hqprime)
    (S : Finset (FinPlace F)) :
    layerEulerReading ℓ E b w S (layerCyclotomicQuotientCharacter ℓ E b ψ) =
      (1 - (cyclotomicDirichletCharacter ψ (q : ZMod (ℓ ^ b))) ^
          w.asIdeal.inertiaDeg (𝓞 ℚ) * (q : ℂ) ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) *
      (∏ v ∈ S, (1 - QZChar.artinHeckeChar
        (pullbackQZChar (layerPlusSubgroup ℓ E b)
          (layerCyclotomicQuotientCharacter ℓ E b ψ)) v.asIdeal)) *
      QZChar.artinHeckeL
        (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) 0 := by
  rw [layerEulerReading, layerCyclotomic_smoothingFactor_above_ratPlace
    ℓ E b q hqprime ψ hqM w hw, artinHeckeL_layerCyclotomicQuotientCharacter]

end LayerCharacter

section DyadicDepletion

private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
variable (b : ℕ)

private local instance : NeZero (2 ^ b) := ⟨pow_ne_zero b (by decide)⟩

local notation "F" => maximalRealSubfield E

/-- The exact dyadic depletion product for the literal layer character, indexed
by the full finite fibre over the unique rational dyadic place. -/
theorem dyadicDepletion_layerCyclotomic_eq_full_fibre
    (ψ : (ZMod (2 ^ b))ˣ →* Multiplicative QZ) :
    (∏ v ∈ (finite_natCast_mem (K := F) 2).toFinset,
        (1 - QZChar.artinHeckeChar
          (pullbackQZChar (layerPlusSubgroup 2 E b)
            (layerCyclotomicQuotientCharacter 2 E b ψ)) v.asIdeal)) =
      ∏ v ∈ (finite_below_preimage (L := F) {ratPlace Nat.prime_two}
        (Set.finite_singleton (ratPlace Nat.prime_two))).toFinset,
        (1 - QZChar.artinHeckeChar
          (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) v.asIdeal) := by
  rw [finite_natCast_two_realBase_toFinset_eq_singleton_fibre E]
  apply Finset.prod_congr rfl
  intro v _
  rw [pullbackQZChar_layerCyclotomicQuotientCharacter]

/-- **Literal dyadic `layerEulerReading` on the real base.**  The first factor
has the exact norm of the smoothing place.  The second factor is the full
fibre product corresponding to rational modulus `2^b` (for `b > 0`), and the
last is the primitive Artin value of the actual restricted character. -/
theorem layerEulerReading_two_dyadic_layerCyclotomic (q : ℕ)
    (hqprime : q.Prime) (ψ : (ZMod (2 ^ b))ˣ →* Multiplicative QZ)
    (hqM : q.Coprime (2 ^ b)) (w : FinPlace F) (hw : w.below ℚ = ratPlace hqprime) :
    layerEulerReading 2 E b w (finite_natCast_mem (K := F) 2).toFinset
        (layerCyclotomicQuotientCharacter 2 E b ψ) =
      (1 - (cyclotomicDirichletCharacter ψ (q : ZMod (2 ^ b))) ^
          w.asIdeal.inertiaDeg (𝓞 ℚ) * (q : ℂ) ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) *
      (∏ v ∈ (finite_below_preimage (L := F) {ratPlace Nat.prime_two}
          (Set.finite_singleton (ratPlace Nat.prime_two))).toFinset,
        (1 - QZChar.artinHeckeChar
          (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) v.asIdeal)) *
      QZChar.artinHeckeL
        (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) 0 := by
  rw [layerEulerReading_layerCyclotomic_above_ratPlace
    2 E b q hqprime ψ hqM w hw, dyadicDepletion_layerCyclotomic_eq_full_fibre]

/-- A ramified local character has depletion factor exactly one.  This is the
correct sufficient condition for deleting a factor; unramified restricted
characters can have nontrivial factors even when the downstairs character is
ramified. -/
theorem one_sub_artinHeckeChar_eq_one_of_ramified {K : Type}
    [Field K] [EmbeddedNumberField K] (χ : QZChar Gal(Ω/K)) (v : FinPlace K)
    (hram : ¬ inertiaGroup Gal(Ω/K) (placeOver v) ≤ QZChar.ker χ) :
    1 - QZChar.artinHeckeChar χ v.asIdeal = 1 := by
  rw [QZChar.artinHeckeChar_prime_of_ramified χ hram, sub_zero]

/-- If the restricted residue character is ramified at every place above two,
the complete dyadic depletion product is one.  No assertion is made without
this explicit conductor/inertia hypothesis. -/
theorem dyadicDepletion_layerCyclotomic_eq_one_of_ramified
    (ψ : (ZMod (2 ^ b))ˣ →* Multiplicative QZ)
    (hram : ∀ w : FinPlace F, w.below ℚ = ratPlace Nat.prime_two →
      ¬ inertiaGroup Gal(Ω/F) (placeOver w) ≤
        QZChar.ker (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ))) :
    (∏ v ∈ (finite_natCast_mem (K := F) 2).toFinset,
        (1 - QZChar.artinHeckeChar
          (pullbackQZChar (layerPlusSubgroup 2 E b)
            (layerCyclotomicQuotientCharacter 2 E b ψ)) v.asIdeal)) = 1 := by
  rw [dyadicDepletion_layerCyclotomic_eq_full_fibre]
  apply Finset.prod_eq_one
  intro w hw
  have hw' : w.below ℚ = ratPlace Nat.prime_two := by
    have := (Set.Finite.mem_toFinset _).1 hw
    exact this
  exact one_sub_artinHeckeChar_eq_one_of_ramified _ _ (hram w hw')

/-- Under the explicitly stated dyadic inertia hypothesis, the general-`F`
reading retains only its norm-powered smoothing factor and the restricted
primitive Artin value. -/
theorem layerEulerReading_two_dyadic_layerCyclotomic_of_ramified (q : ℕ)
    (hqprime : q.Prime) (ψ : (ZMod (2 ^ b))ˣ →* Multiplicative QZ)
    (hqM : q.Coprime (2 ^ b)) (w : FinPlace F) (hw : w.below ℚ = ratPlace hqprime)
    (hram : ∀ v : FinPlace F, v.below ℚ = ratPlace Nat.prime_two →
      ¬ inertiaGroup Gal(Ω/F) (placeOver v) ≤
        QZChar.ker (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ))) :
    layerEulerReading 2 E b w (finite_natCast_mem (K := F) 2).toFinset
        (layerCyclotomicQuotientCharacter 2 E b ψ) =
      (1 - (cyclotomicDirichletCharacter ψ (q : ZMod (2 ^ b))) ^
          w.asIdeal.inertiaDeg (𝓞 ℚ) * (q : ℂ) ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) *
      QZChar.artinHeckeL
        (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) 0 := by
  rw [layerEulerReading_layerCyclotomic_above_ratPlace
    2 E b q hqprime ψ hqM w hw, dyadicDepletion_layerCyclotomic_eq_one_of_ramified
    E b ψ hram, mul_one]

end DyadicDepletion

end DKSW.GeneralFComparison

#print axioms DKSW.GeneralFComparison.layerCyclotomicQuotientCharacter
#print axioms DKSW.GeneralFComparison.qzToComplex_layerCyclotomicQuotientCharacter
#print axioms DKSW.GeneralFComparison.pullbackQZChar_layerCyclotomicQuotientCharacter
#print axioms DKSW.GeneralFComparison.layerEulerReading_layerCyclotomicQuotientCharacter
#print axioms DKSW.GeneralFComparison.layerCyclotomic_smoothingFactor_above_ratPlace
#print axioms DKSW.GeneralFComparison.layerEulerReading_layerCyclotomic_above_ratPlace
#print axioms DKSW.GeneralFComparison.dyadicDepletion_layerCyclotomic_eq_full_fibre
#print axioms DKSW.GeneralFComparison.dyadicDepletion_layerCyclotomic_eq_one_of_ramified
