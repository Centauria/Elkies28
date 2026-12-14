import K28AB2TwoPrimary
import K28AB3ModTwoExact
import K28Audit.AxiomCheck
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option maxRecDepth 1000000

/-!
# AB4: splitting the actual presented two-primary component

Under only the real row relations `hrows`, the actual map from the signed
presentation to the real ordinary class group has an injective restriction on
two-primary components, and this restriction has an additive retraction.  The
proof identifies the image modulo `2C` with the range of the real mod-two
ordinary presentation, uses the actual mod-four cardinality `2^20`, and then
applies the linear-algebra left-inverse lemma over `ZMod 2`.

No mod-two generation, integral generation, presentation-cardinality value,
class-number value, global index, or odd-primary conclusion is assumed.
-/

namespace Elkies28.K28AB4TwoPrimarySplit

open K28OrdinarySemanticCompat K28IntegralKernelObstruction K28ModFourConsequence

noncomputable section

/-- Reduction of an actual presentation class to the real ordinary class
group, via the AB2 presented map. -/
noncomputable def twoPrimaryToOrdinary
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    AddCommGroup.primaryComponent Presented 2 →+ OrdinaryClassGroup28 :=
  (AddCommGroup.primaryComponent OrdinaryClassGroup28 2).subtype.comp
    (K28AB2TwoPrimary.ordinaryTwoPrimaryMap hrows)

/-- The actual presented two-primary map followed by the reduction
`C → C/2C`. -/
noncomputable def twoPrimaryModTwo
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    AddCommGroup.primaryComponent Presented 2 →+
      (OrdinaryClassGroup28 ⧸
        (TwoRankQuotient.twoMap OrdinaryClassGroup28).range) :=
  (ClassRankMatrix.modTwoQuot OrdinaryClassGroup28).comp
    (twoPrimaryToOrdinary hrows)

@[simp] theorem twoPrimaryToOrdinary_apply
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (x : AddCommGroup.primaryComponent Presented 2) :
    twoPrimaryToOrdinary hrows x =
      K28AB2TwoPrimary.presentedToOrdinary hrows (x : Presented) := rfl

@[simp] theorem twoPrimaryModTwo_apply
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (x : AddCommGroup.primaryComponent Presented 2) :
    twoPrimaryModTwo hrows x =
      ClassRankMatrix.modTwoQuot OrdinaryClassGroup28
        (twoPrimaryToOrdinary hrows x) := rfl

/-- The value of the actual presented map on a literal quotient class. -/
theorem presentedToOrdinary_mkQ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (x : OrdinaryCoordinates) :
    K28AB2TwoPrimary.presentedToOrdinary hrows
        (Submodule.Quotient.mk x) =
      K28OrdinaryPresentation.ordinaryPi x := by
  exact fullMatrixRelations.liftQ_apply K28OrdinaryPresentation.ordinaryPi
    (h := K28AB2TwoPrimary.fullRelations_le_ker_of_raw_relations hrows) x

/-- On a literal quotient class, the actual presented map mod two agrees with
the real ordinary mod-two presentation of the reduced vector. -/
theorem modTwoQuot_presentedToOrdinary_mkQ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (x : OrdinaryCoordinates) :
    ClassRankMatrix.modTwoQuot OrdinaryClassGroup28
        (K28AB2TwoPrimary.presentedToOrdinary hrows
          (Submodule.Quotient.mk x)) =
      ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime
        (rawRowModTwo x) := by
  rw [presentedToOrdinary_mkQ hrows x]
  rw [← produced_ordinaryPi_eq_rankBridgePi]
  exact (ordinaryPiModTwo_rawRow K28OrdinaryPresentation.ordinaryPrime x).symm

/-- The complementary odd factor of the actual presentation cardinality. -/
theorem ordCompl_two_odd :
    Odd (ordCompl[2] (Nat.card Presented)) := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have hN : Nat.card Presented ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  exact (Nat.coprime_ordCompl Nat.prime_two hN).odd_of_left

/-- In `C/2C`, multiplying by an odd natural number does not change a class. -/
theorem modTwoQuot_nsmul_eq_of_odd {G : Type*} [AddCommGroup G]
    {d : ℕ} (hd : Odd d) (g : G) :
    ClassRankMatrix.modTwoQuot G (d • g) =
      ClassRankMatrix.modTwoQuot G g := by
  set q := ClassRankMatrix.modTwoQuot G
  have hq2 : ∀ y : G ⧸ (TwoRankQuotient.twoMap G).range,
      (2 : ℕ) • y = 0 := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H c =>
        rw [← QuotientAddGroup.mk_nsmul]
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨c, rfl⟩
  obtain ⟨k, rfl⟩ := hd
  calc
    q ((2 * k + 1) • g) = (2 * k + 1) • q g := map_nsmul q _ g
    _ = q g := by
      rw [add_nsmul, one_nsmul]
      have hzero : (2 * k) • q g = 0 := by
        rw [mul_nsmul (q g) 2 k, hq2, smul_zero]
      rw [hzero, zero_add]

/-- The set of values of the actual presented two-primary map modulo two is
exactly the range of the real ordinary mod-two presentation. -/
theorem range_twoPrimaryModTwo_eq_range_ordinaryPiModTwo_of_raw_relations
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Set.range (twoPrimaryModTwo hrows) =
      Set.range (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := fullMatrixRelations.mkQ_surjective (x : Presented)
    change Submodule.Quotient.mk v = (x : Presented) at hv
    refine ⟨rawRowModTwo v, ?_⟩
    have h := modTwoQuot_presentedToOrdinary_mkQ hrows v
    rw [hv] at h
    rw [twoPrimaryModTwo_apply, twoPrimaryToOrdinary_apply]
    exact h.symm
  · rintro ⟨v, rfl⟩
    let x : OrdinaryCoordinates := fun j => ((v j).val : ℤ)
    have hx : rawRowModTwo x = v := by
      funext j
      exact ZMod.intCast_zmod_cast (v j)
    rw [← hx]
    let d : ℕ := ordCompl[2] (Nat.card Presented)
    have hd : Odd d := ordCompl_two_odd
    have hmem : d • (Submodule.Quotient.mk x : Presented) ∈
        AddCommGroup.primaryComponent Presented 2 := by
      letI : Finite Presented := K28ActualModFourMath.finite_literal
      apply AddCommGroup.mem_primaryComponent.mpr
      refine ⟨(Nat.card Presented).factorization 2, ?_⟩
      rw [smul_smul, Nat.ordProj_mul_ordCompl_eq_self, card_nsmul_eq_zero']
    refine ⟨⟨d • (Submodule.Quotient.mk x : Presented), hmem⟩, ?_⟩
    have h1 : ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime
        (rawRowModTwo x) =
        ClassRankMatrix.modTwoQuot OrdinaryClassGroup28
          (K28AB2TwoPrimary.presentedToOrdinary hrows
            (Submodule.Quotient.mk x)) :=
      (modTwoQuot_presentedToOrdinary_mkQ hrows x).symm
    have h2 : ClassRankMatrix.modTwoQuot OrdinaryClassGroup28
        (K28AB2TwoPrimary.presentedToOrdinary hrows
          (Submodule.Quotient.mk x)) =
        ClassRankMatrix.modTwoQuot OrdinaryClassGroup28
          (K28AB2TwoPrimary.presentedToOrdinary hrows
            (d • (Submodule.Quotient.mk x : Presented))) := by
      rw [map_nsmul]
      exact (modTwoQuot_nsmul_eq_of_odd
        (G := OrdinaryClassGroup28) hd
        (K28AB2TwoPrimary.presentedToOrdinary hrows
          (Submodule.Quotient.mk x))).symm
    have h3 : ClassRankMatrix.modTwoQuot OrdinaryClassGroup28
        (K28AB2TwoPrimary.presentedToOrdinary hrows
          (d • (Submodule.Quotient.mk x : Presented))) =
        twoPrimaryModTwo hrows
          ⟨d • (Submodule.Quotient.mk x : Presented), hmem⟩ := by
      rw [twoPrimaryModTwo_apply, twoPrimaryToOrdinary_apply]
    exact (h1.trans (h2.trans h3)).symm

/-- The real ordinary mod-two range has exactly `2^20` elements.
This follows only from AB1's dimension `20`. -/
theorem ordinary_modTwo_range_card_of_raw_relations
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Nat.card (Set.range (ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime)) = 2 ^ 20 := by
  let e : Set.range (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) ≃
      LinearMap.range (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) :=
    Equiv.subtypeEquivRight (fun y => by
      simp only [Set.mem_range, LinearMap.mem_range])
  rw [Nat.card_congr e]
  haveI : Module.Finite (ZMod 2)
      (LinearMap.range (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :=
    Module.Finite.of_surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime).rangeRestrict
      (LinearMap.surjective_rangeRestrict _)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2)
    (V := LinearMap.range
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime))]
  rw [K28AB3ModTwoExact.ordinary_modTwo_range_finrank_eq_twenty_of_raw_relations hrows]
  simp [Nat.card_zmod]

/-- The set of values of the actual presented two-primary map modulo two has
exactly `2^20` elements. -/
theorem twoPrimaryModTwo_range_card_of_raw_relations
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Nat.card (Set.range (twoPrimaryModTwo hrows)) = 2 ^ 20 := by
  rw [range_twoPrimaryModTwo_eq_range_ordinaryPiModTwo_of_raw_relations hrows]
  exact ordinary_modTwo_range_card_of_raw_relations hrows

/-- The actual presented two-primary map modulo two is injective. -/
theorem twoPrimaryModTwo_injective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
  Function.Injective (twoPrimaryModTwo hrows) := by
  let u := twoPrimaryModTwo hrows
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have hdomain : Nat.card (AddCommGroup.primaryComponent Presented 2) =
      2 ^ 20 := by
    exact K28ActualModFourMath.literal_twoPrimary_card
  have hrangeSet : Nat.card (Set.range u) = 2 ^ 20 :=
    twoPrimaryModTwo_range_card_of_raw_relations hrows
  let e : AddMonoidHom.range u ≃ Set.range u :=
    Equiv.subtypeEquivRight (fun y => by
      simp only [AddMonoidHom.mem_range, Set.mem_range])
  have hrange : Nat.card (AddMonoidHom.range u) = 2 ^ 20 := by
    rw [Nat.card_congr e]
    exact hrangeSet
  change Function.Injective u
  have hcard := AddSubgroup.card_ker_mul_card_range u
  rw [hdomain, hrange] at hcard
  have hker1 : Nat.card u.ker = 1 := by
    have hp : 0 < 2 ^ 20 := by positivity
    exact Nat.eq_of_mul_eq_mul_right hp (by simpa using hcard)
  have hkerbot : u.ker = ⊥ := (u.ker).eq_bot_of_card_eq hker1
  exact (AddMonoidHom.ker_eq_bot_iff u).mp hkerbot

/-- The actual presented two-primary restriction into the ordinary class
group is injective. -/
theorem twoPrimaryToOrdinary_injective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Function.Injective (twoPrimaryToOrdinary hrows) := by
  intro x y hxy
  apply twoPrimaryModTwo_injective hrows
  show twoPrimaryModTwo hrows x = twoPrimaryModTwo hrows y
  simp only [twoPrimaryModTwo, AddMonoidHom.comp_apply, hxy]

/-- The AB2 map on primary components is injective, strengthening the previous
surjectivity statement which needed `hpi`. -/
theorem ordinaryTwoPrimaryMap_injective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Function.Injective (K28AB2TwoPrimary.ordinaryTwoPrimaryMap hrows) := by
  intro x y hxy
  apply twoPrimaryToOrdinary_injective hrows
  exact congrArg Subtype.val hxy

/-- The actual restricted map has an additive left inverse. -/
theorem exists_leftInverse_twoPrimaryToOrdinary
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    ∃ r : OrdinaryClassGroup28 →+
        AddCommGroup.primaryComponent Presented 2,
      ∀ x, r (twoPrimaryToOrdinary hrows x) = x := by
  let e := K28ActualModFourMath.literal_twoPrimary_equiv
  let q := ClassRankMatrix.modTwoQuot OrdinaryClassGroup28
  let u := twoPrimaryModTwo hrows
  let uLin : (Fin 20 → ZMod 2) →ₗ[ZMod 2]
      (OrdinaryClassGroup28 ⧸
        (TwoRankQuotient.twoMap OrdinaryClassGroup28).range) :=
    (u.comp e.symm.toAddMonoidHom).toZModLinearMap 2
  have hu_inj : Function.Injective u := twoPrimaryModTwo_injective hrows
  have huLin_inj : Function.Injective uLin := by
    intro a b hab
    apply e.symm.injective
    apply hu_inj
    simpa [uLin, u] using hab
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective uLin
    (LinearMap.ker_eq_bot.mpr huLin_inj)
  refine ⟨e.symm.toAddMonoidHom.comp (g.toAddMonoidHom.comp q), ?_⟩
  intro x
  have hg' : ∀ y, g (uLin y) = y := by
    intro y
    have hy := congrArg (fun L : (Fin 20 → ZMod 2) →ₗ[ZMod 2]
        (Fin 20 → ZMod 2) => L y) hg
    simpa using hy
  have hux : q (twoPrimaryToOrdinary hrows x) = uLin (e x) := by
    change u x = u (e.symm (e x))
    rw [e.symm_apply_apply]
  change e.symm (g (q (twoPrimaryToOrdinary hrows x))) = x
  rw [hux, hg', e.symm_apply_apply]

/-- The chosen additive retraction onto the actual presented two-primary
component. -/
noncomputable def twoPrimaryRetraction
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    OrdinaryClassGroup28 →+ AddCommGroup.primaryComponent Presented 2 :=
  Classical.choose (exists_leftInverse_twoPrimaryToOrdinary hrows)

theorem twoPrimaryRetraction_leftInverse
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (x : AddCommGroup.primaryComponent Presented 2) :
    twoPrimaryRetraction hrows (twoPrimaryToOrdinary hrows x) = x :=
  Classical.choose_spec (exists_leftInverse_twoPrimaryToOrdinary hrows) x

/-- Splitting of the real ordinary class group by the actual retraction. -/
noncomputable def twoPrimarySplit
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    OrdinaryClassGroup28 ≃+
      AddCommGroup.primaryComponent Presented 2 ×
        (twoPrimaryRetraction hrows).ker :=
  { toFun := fun c =>
      (twoPrimaryRetraction hrows c,
        ⟨c - twoPrimaryToOrdinary hrows (twoPrimaryRetraction hrows c), by
          change twoPrimaryRetraction hrows
            (c - twoPrimaryToOrdinary hrows (twoPrimaryRetraction hrows c)) = 0
          rw [map_sub, twoPrimaryRetraction_leftInverse, sub_self]⟩)
    invFun := fun xd =>
      twoPrimaryToOrdinary hrows xd.1 + (xd.2 : OrdinaryClassGroup28)
    map_add' := by
      intro a b
      apply Prod.ext
      · simp
      · apply Subtype.ext
        change (a + b) - twoPrimaryToOrdinary hrows
              (twoPrimaryRetraction hrows (a + b)) =
            (a - twoPrimaryToOrdinary hrows
                (twoPrimaryRetraction hrows a)) +
              (b - twoPrimaryToOrdinary hrows
                (twoPrimaryRetraction hrows b))
        rw [map_add, map_add]
        abel
    left_inv := by
      intro c
      change twoPrimaryToOrdinary hrows (twoPrimaryRetraction hrows c) +
        (c - twoPrimaryToOrdinary hrows (twoPrimaryRetraction hrows c)) = c
      abel
    right_inv := by
      rintro ⟨x, d⟩
      apply Prod.ext
      · change twoPrimaryRetraction hrows
          (twoPrimaryToOrdinary hrows x + (d : OrdinaryClassGroup28)) = x
        rw [map_add, twoPrimaryRetraction_leftInverse, d.property, add_zero]
      · apply Subtype.ext
        change (twoPrimaryToOrdinary hrows x + (d : OrdinaryClassGroup28)) -
          twoPrimaryToOrdinary hrows (twoPrimaryRetraction hrows
            (twoPrimaryToOrdinary hrows x + (d : OrdinaryClassGroup28))) =
          (d : OrdinaryClassGroup28)
        rw [map_add, twoPrimaryRetraction_leftInverse, d.property, add_zero]
        abel }

/-- Complete product decomposition of the real ordinary class group using the
literal presented two-primary equivalence and the actual retraction kernel. -/
noncomputable def ordinaryTwoPrimarySplit
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    OrdinaryClassGroup28 ≃+
      (Fin 20 → ZMod 2) ×
        (twoPrimaryRetraction hrows).ker :=
  (twoPrimarySplit hrows).trans
    (AddEquiv.prodCongr K28ActualModFourMath.literal_twoPrimary_equiv
      (AddEquiv.refl (twoPrimaryRetraction hrows).ker))

#print sig twoPrimaryToOrdinary
#print sig twoPrimaryModTwo
#print sig presentedToOrdinary_mkQ
#print sig modTwoQuot_presentedToOrdinary_mkQ
#print sig ordCompl_two_odd
#print sig modTwoQuot_nsmul_eq_of_odd
#print sig range_twoPrimaryModTwo_eq_range_ordinaryPiModTwo_of_raw_relations
#print sig twoPrimaryModTwo_range_card_of_raw_relations
#print sig twoPrimaryModTwo_injective
#print sig twoPrimaryToOrdinary_injective
#print sig ordinaryTwoPrimaryMap_injective
#print sig exists_leftInverse_twoPrimaryToOrdinary
#print sig twoPrimaryRetraction
#print sig twoPrimaryRetraction_leftInverse
#print sig twoPrimarySplit
#print sig ordinaryTwoPrimarySplit
#print axioms twoPrimaryToOrdinary
#print axioms twoPrimaryModTwo
#print axioms presentedToOrdinary_mkQ
#print axioms modTwoQuot_presentedToOrdinary_mkQ
#print axioms ordCompl_two_odd
#print axioms modTwoQuot_nsmul_eq_of_odd
#print axioms range_twoPrimaryModTwo_eq_range_ordinaryPiModTwo_of_raw_relations
#print axioms twoPrimaryModTwo_range_card_of_raw_relations
#print axioms twoPrimaryModTwo_injective
#print axioms twoPrimaryToOrdinary_injective
#print axioms ordinaryTwoPrimaryMap_injective
#print axioms exists_leftInverse_twoPrimaryToOrdinary
#print axioms twoPrimaryRetraction
#print axioms twoPrimaryRetraction_leftInverse
#print axioms twoPrimarySplit
#print axioms ordinaryTwoPrimarySplit
assert_axioms_only twoPrimaryToOrdinary twoPrimaryModTwo presentedToOrdinary_mkQ
  modTwoQuot_presentedToOrdinary_mkQ ordCompl_two_odd modTwoQuot_nsmul_eq_of_odd
  range_twoPrimaryModTwo_eq_range_ordinaryPiModTwo_of_raw_relations
  twoPrimaryModTwo_range_card_of_raw_relations twoPrimaryModTwo_injective
  twoPrimaryToOrdinary_injective ordinaryTwoPrimaryMap_injective
  exists_leftInverse_twoPrimaryToOrdinary twoPrimaryRetraction
  twoPrimaryRetraction_leftInverse twoPrimarySplit ordinaryTwoPrimarySplit

end
end Elkies28.K28AB4TwoPrimarySplit
