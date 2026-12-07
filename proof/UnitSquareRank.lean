/-
Exact dimension formulas for S-unit square classes, including the actual
Elkies factor ring and its literal primesAbove set.  No numerical cardinality
or ordinary-unit-rank fact for that concrete set is assumed globally.
-/
import NormUnitLocalized
import UnitsSquareClasses
import Mathlib.SetTheory.Cardinal.NatCard

open Polynomial NumberField WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

namespace Elkies28.UnitSquares

noncomputable section

variable {B F : Type*} [CommRing B] [IsDedekindDomain B]
  [Field F] [Algebra B F] [IsFractionRing B F] [CharZero F]

/-- The ambient unit `-1`, viewed as an S-unit. -/
def negOneSUnit (S : Set (HeightOneSpectrum B)) : S.unit F :=
  ⟨-1, by
    intro v hv
    simp⟩

/-- The nontrivial element of the 2-torsion of the S-unit group. -/
def negOneSTorsion (S : Set (HeightOneSpectrum B)) :
    Submodule.torsionBy ℤ (Additive (S.unit F)) (((2 : ℕ) : ℤ)) :=
  ⟨Additive.ofMul (negOneSUnit (F := F) S), by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp [two_nsmul, negOneSUnit]⟩

lemma negOneSTorsion_ne_zero (S : Set (HeightOneSpectrum B)) :
    negOneSTorsion (F := F) S ≠ 0 := by
  intro h
  have hc := congrArg
    (fun x : Submodule.torsionBy ℤ (Additive (S.unit F)) 2 =>
      (((Additive.toMul (x : Additive (S.unit F)) : S.unit F) : Fˣ) : F)) h
  have hne : (-1 : F) ≠ 1 := by norm_num
  exact hne (by simpa [negOneSTorsion, negOneSUnit] using hc)

/-- Every S-unit 2-torsion element is either zero or `negOneSTorsion`. -/
lemma eq_zero_or_negOneSTorsion (S : Set (HeightOneSpectrum B))
    (x : Submodule.torsionBy ℤ (Additive (S.unit F)) 2) :
    x = 0 ∨ x = negOneSTorsion (F := F) S := by
  have hx : (2 : ℕ) • (x : Additive (S.unit F)) = 0 :=
    AddSubgroup.torsionBy.nsmul_iff.mp x.2
  have hsquare : Additive.toMul (x : Additive (S.unit F)) *
      Additive.toMul (x : Additive (S.unit F)) = 1 := by
    have hb := congrArg Additive.toMul hx
    simpa only [two_nsmul, toMul_add, toMul_zero] using hb
  have hfield : (((((Additive.toMul (x : Additive (S.unit F))) : S.unit F) : Fˣ) : F)) ^ 2 = 1 := by
    have hh := congrArg (fun g : S.unit F => (((g : Fˣ)) : F)) hsquare
    simpa [pow_two] using hh
  rcases sq_eq_one_iff.mp hfield with h | h
  · left
    apply Subtype.ext
    apply Additive.ofMul.injective
    apply Subtype.ext
    apply Units.ext
    exact h
  · right
    apply Subtype.ext
    apply Additive.ofMul.injective
    apply Subtype.ext
    apply Units.ext
    exact h

/-- In characteristic zero the S-unit 2-torsion has exactly two elements. -/
theorem natCard_sUnit_torsion_two_eq (S : Set (HeightOneSpectrum B)) :
    Nat.card (Submodule.torsionBy ℤ (Additive (S.unit F)) 2) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨0, negOneSTorsion (F := F) S, (negOneSTorsion_ne_zero (F := F) S).symm, ?_⟩
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact eq_zero_or_negOneSTorsion S x

/-- Exact F2-dimension of S-unit square classes over a general Dedekind base. -/
theorem finrank_unitSquareClasses_eq (S : Set (HeightOneSpectrum B))
    [IsMulFG Bˣ] (hS : S.Finite) :
    letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
      (F := F) S)) := Elkies28.NormUnitClass.unitSquareClassesZMod2Module S
    Module.finrank (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
      (F := F) S)) = Module.finrank ℤ (Additive (S.unit F)) + 1 := by
  letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
    (F := F) S)) := Elkies28.NormUnitClass.unitSquareClassesZMod2Module S
  letI : Finite (Elkies28.NormUnitClass.UnitSquareClasses (F := F) S) :=
    Elkies28.NormUnitClass.finite_unitSquareClasses S hS
  letI : Module.Finite (ZMod 2) (Additive
    (Elkies28.NormUnitClass.UnitSquareClasses (F := F) S)) := Module.Finite.of_finite
  have hc := SelmerUnitClass.natCard_sUnit_quot_pow (R := B) (K := F) S 2 hS
  have ht : Nat.card (Submodule.torsionBy ℤ (Additive (S.unit F))
      (((2 : ℕ) : ℤ))) = 2 := natCard_sUnit_torsion_two_eq S
  rw [ht] at hc
  have hU : Nat.card (Elkies28.NormUnitClass.UnitSquareClasses (F := F) S) =
      2 ^ Module.finrank (ZMod 2) (Additive
        (Elkies28.NormUnitClass.UnitSquareClasses (F := F) S)) := by
    calc
      Nat.card (Elkies28.NormUnitClass.UnitSquareClasses (F := F) S) =
          Nat.card (Additive (Elkies28.NormUnitClass.UnitSquareClasses
            (F := F) S)) := Nat.card_congr (Additive.ofMul : _ ≃ _)
      _ = 2 ^ Module.finrank (ZMod 2) (Additive
          (Elkies28.NormUnitClass.UnitSquareClasses (F := F) S)) := by
        simpa using Module.natCard_eq_pow_finrank (K := ZMod 2)
          (V := Additive (Elkies28.NormUnitClass.UnitSquareClasses (F := F) S))
  rw [hU] at hc
  apply Nat.pow_right_injective (a := 2) (by norm_num)
  simpa [pow_succ] using hc

/-- The same formula after inserting the standard S-unit rank formula. -/
theorem finrank_unitSquareClasses_eq_rank_add_ncard (S : Set (HeightOneSpectrum B))
    [Finite (ClassGroup B)] [IsMulFG Bˣ] (hS : S.Finite) :
    letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
      (F := F) S)) := Elkies28.NormUnitClass.unitSquareClassesZMod2Module S
    Module.finrank (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
      (F := F) S)) = Module.finrank ℤ (Additive Bˣ) + S.ncard + 1 := by
  letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
    (F := F) S)) := Elkies28.NormUnitClass.unitSquareClassesZMod2Module S
  rw [finrank_unitSquareClasses_eq S hS, IsDedekindDomain.finrank_sUnit F S hS]

/-- Number-field specialization: rank, finite-place count, and the sign class. -/
theorem finrank_unitSquareClasses_numberField (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
      (F := F) S)) := Elkies28.NormUnitClass.unitSquareClassesZMod2Module S
    Module.finrank (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
      (F := F) S)) = NumberField.Units.rank F + S.ncard + 1 := by
  letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
    (F := F) S)) := Elkies28.NormUnitClass.unitSquareClassesZMod2Module S
  rw [finrank_unitSquareClasses_eq S hS,
    IsDedekindDomain.finrank_sUnit_of_numberField F S hS]

#print axioms Elkies28.UnitSquares.natCard_sUnit_torsion_two_eq
#print axioms Elkies28.UnitSquares.finrank_unitSquareClasses_eq
#print axioms Elkies28.UnitSquares.finrank_unitSquareClasses_eq_rank_add_ncard
#print axioms Elkies28.UnitSquares.finrank_unitSquareClasses_numberField

end

end Elkies28.UnitSquares

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField

noncomputable section

local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (AdjoinRoot (e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) e28Factor

/-- Exact reduction of the actual 29-dimensional unit-space assertion to the
ordinary unit rank of the *factor integral closure* and the ncard of the
*literal primesAbove set*.  No K28 ring equivalence is hidden in this step. -/
theorem dimE28UnitSquare_eq_rank_add_ncard :
    dimE28UnitSquare =
      Module.finrank ℤ (Additive
        (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)ˣ) +
      (FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard + 1 := by
  let B := ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor
  let T := FactorPrimesAbove ElkiesDescent.e28Normal
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor
  letI : Module.IsTorsionFree (𝓞 ℚ) B :=
    ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ) e28Factor
  letI : Finite (ClassGroup B) := NumberField.finite_classGroup_integralClosure ℚ
    (AdjoinRoot (e28Factor : Polynomial ℚ))
  letI : IsMulFG Bˣ := NumberField.fg_units_integralClosure ℚ
    (AdjoinRoot (e28Factor : Polynomial ℚ))
  have hT : T.Finite := HeightOneSpectrum.primesAbove_finite (𝓞 ℚ) B
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))
  exact Elkies28.UnitSquares.finrank_unitSquareClasses_eq_rank_add_ncard T hT

/-- Remaining arithmetic inputs for `hU = 29`, stated on the actual objects. -/
theorem dimE28UnitSquare_eq_29_of_unit_rank_and_ncard
    (hrank : Module.finrank ℤ (Additive
      (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)ˣ) = 2)
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26) :
    dimE28UnitSquare = 29 := by
  rw [dimE28UnitSquare_eq_rank_add_ncard, hrank, hcard]

#print axioms Elkies28.E28Norm.dimE28UnitSquare_eq_rank_add_ncard
#print axioms Elkies28.E28Norm.dimE28UnitSquare_eq_29_of_unit_rank_and_ncard

end

end Elkies28.E28Norm

namespace Elkies28.UnitSquares

noncomputable section

variable {R B : Type*} [CommRing R] [IsDedekindDomain R]
  [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]

/-- The primes above S are the disjoint union, indexed by `v : S`, of their
fibres of the `under` map.  This equivalence does not enumerate any fibre. -/
noncomputable def primesAboveEquivSigma (S : Set (HeightOneSpectrum R)) :
    HeightOneSpectrum.primesAbove R B S ≃
      Σ v : S, {w : HeightOneSpectrum B // w.under R = v} where
  toFun w :=
    ⟨⟨w.1.under R, (HeightOneSpectrum.mem_primesAbove_iff R B S w.1).mp w.2⟩,
      ⟨w.1, rfl⟩⟩
  invFun x :=
    ⟨x.2.1, (HeightOneSpectrum.mem_primesAbove_iff R B S x.2.1).mpr (by
      rw [x.2.2]
      exact x.1.2)⟩
  left_inv w := rfl
  right_inv x := by
    rcases x with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    dsimp at hw
    cases hw
    rfl

/-- The literal primesAbove cardinality is exactly the sum of the fibre
cardinalities.  Splitting certificates can therefore be supplied prime by
prime, without equating the set with an ordinary K28 prime set. -/
theorem ncard_primesAbove_eq_sum_fibres [Module.IsTorsionFree R B]
    (S : Set (HeightOneSpectrum R)) (hS : S.Finite) :
    letI : Fintype S := hS.fintype
    (HeightOneSpectrum.primesAbove R B S).ncard =
      ∑ v : S, Nat.card {w : HeightOneSpectrum B // w.under R = v} := by
  have hT : (HeightOneSpectrum.primesAbove R B S).Finite :=
    HeightOneSpectrum.primesAbove_finite R B hS
  letI : Finite S := hS
  letI : Fintype S := Fintype.ofFinite S
  letI : Finite (HeightOneSpectrum.primesAbove R B S) := hT
  letI (v : S) : Finite {w : HeightOneSpectrum B // w.under R = v} :=
    Finite.of_injective
      (fun w => (⟨w.1, (HeightOneSpectrum.mem_primesAbove_iff R B S w.1).mpr (by
        rw [w.2]
        exact v.2)⟩ : HeightOneSpectrum.primesAbove R B S))
      (fun _ _ h => Subtype.ext (congrArg
        (fun z : HeightOneSpectrum.primesAbove R B S => (z : HeightOneSpectrum B)) h))
  calc
    (HeightOneSpectrum.primesAbove R B S).ncard =
        Nat.card (HeightOneSpectrum.primesAbove R B S) :=
      (Nat.card_coe_set_eq _).symm
    _ = Nat.card (Σ v : S, {w : HeightOneSpectrum B // w.under R = v}) :=
      Nat.card_congr (primesAboveEquivSigma (R := R) (B := B) S)
    _ = ∑ v : S, Nat.card {w : HeightOneSpectrum B // w.under R = v} :=
      Nat.card_sigma

#print axioms Elkies28.UnitSquares.primesAboveEquivSigma
#print axioms Elkies28.UnitSquares.ncard_primesAbove_eq_sum_fibres

end

end Elkies28.UnitSquares

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField

noncomputable section

local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (AdjoinRoot (e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) e28Factor

/-- Actual-unit version with the 26-place obligation exposed as the sum of
literal `under`-fibre cardinalities over the literal bad-prime subtype. -/
theorem dimE28UnitSquare_eq_29_of_unit_rank_and_fibre_sum
    (hrank : Module.finrank ℤ (Additive
      (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)ˣ) = 2)
    (hsum : letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
      ∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ),
        Nat.card {w : HeightOneSpectrum
          (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) //
          w.under (𝓞 ℚ) = v} = 26) :
    dimE28UnitSquare = 29 := by
  let B := ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor
  let S := ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)
  letI : Module.IsTorsionFree (𝓞 ℚ) B :=
    ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ) e28Factor
  apply dimE28UnitSquare_eq_29_of_unit_rank_and_ncard hrank
  rw [Elkies28.UnitSquares.ncard_primesAbove_eq_sum_fibres S
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))]
  exact hsum

#print axioms Elkies28.E28Norm.dimE28UnitSquare_eq_29_of_unit_rank_and_fibre_sum

end

end Elkies28.E28Norm
