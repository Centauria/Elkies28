import K28UnitSquareCover
import TotalRealK28

/-!
# K28 real-unit rank and conditional literal-pair square cover

The actual Dirichlet rank is computed from the three real embeddings of the
K28 cubic.  The torsion units are `±1` by the odd-degree theorem in Mathlib.
These facts instantiate the existing generic fundamental-system cover.

For a supplied pair of actual ring units, the separate final theorem assumes
only two-saturation modulo torsion relative to Dirichlet's fundamental system.
It does not assert that the pair is fundamental, identify a unit index or
regulator, or infer arithmetic from finite-character receipts.

NOT YET: literal K28 `u3`/`u4` ring-unit objects and a Lean proof of their free
square-class spanning hypothesis are not supplied by the inspected modules.
Consequently no unconditional literal-`u3`/`u4` theorem is claimed here.
-/

open NumberField
open scoped BigOperators

namespace Elkies28.K28RealUnitSquareCover

noncomputable section

open Elkies28.K28ClassTwoTorsionBridge
open Elkies28.K28ClassTwoTorsionCharacters
open Elkies28.K28UnitSquareCover

/-- The actual K28 Dirichlet unit rank is two, computed from its three real
infinite places.  No GP, regulator, or finite-residue calculation is used. -/
theorem K28_units_rank_eq_two : Units.rank K28Cubic.K = 2 := by
  rw [Units.rank, K28TotallyReal.card_infinitePlace_eq_three]

set_option linter.defProp false in
/-- The free part of the actual K28 unit group modulo torsion has integer rank
two, directly from Mathlib's `finrank_modTorsion` and the rank computation. -/
def K28_finrank_modTorsion :=
  (Units.finrank_modTorsion K28Cubic.K).trans K28_units_rank_eq_two

/-- Every torsion unit of the actual K28 integer ring is `1` or `-1`. -/
theorem K28_torsion_eq_one_or_neg_one (ζ : (𝓞 K28Cubic.K)ˣ)
    (hζ : ζ ∈ Units.torsion K28Cubic.K) : ζ = 1 ∨ ζ = -1 := by
  apply Units.torsion_eq_one_or_neg_one_of_odd_finrank _ ⟨ζ, hζ⟩
  rw [K28Cubic.finrank_K]
  norm_num

/-- Unconditional Dirichlet cover for the actual K28 field, using the explicit
sign and two genuine lifted `basisModTorsion` vectors. -/
theorem binaryUnitSquareCover_K28_rankTwoFundSystem :
    binaryUnitSquareCover (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
      (rankTwoSignedFundSystem K28Cubic.K K28_units_rank_eq_two) :=
  binaryUnitSquareCover_rankTwoFundSystem K28Cubic.K K28_units_rank_eq_two
    K28_torsion_eq_one_or_neg_one

/-- The sign followed by any supplied pair of genuine algebraic units,
in the order `(-1, u₀, u₁)`. -/
noncomputable def signedUnitFamily (u : Fin 2 → (𝓞 K28Cubic.K)ˣ) :
    Fin 3 → (𝓞 K28Cubic.K)ˣ := ![-1, u 0, u 1]

/-- Binary products of the signed supplied pair, with the sign coefficient
separated from the two free-unit coefficients. -/
lemma unitRepresentativeProduct_signedUnitFamily
    (u : Fin 2 → (𝓞 K28Cubic.K)ˣ) (c₀ : ZMod 2) (e : Fin 2 → ZMod 2) :
    unitRepresentativeProduct (signedUnitFamily u)
        (binaryExponent (rankTwoCoefficients c₀ (e 0) (e 1))) =
      (-1 : (𝓞 K28Cubic.K)ˣ) ^ binaryExponent (fun _ : Unit => c₀) () *
        unitRepresentativeProduct u (binaryExponent e) := by
  by_cases h₀ : c₀ = 0 <;>
    by_cases h₁ : e 0 = 0 <;>
      by_cases h₂ : e 1 = 0 <;>
        simp [h₀, h₁, h₂, unitRepresentativeProduct, signedUnitFamily,
          rankTwoCoefficients, Fin.prod_univ_three, Fin.prod_univ_two, binaryExponent]

/-- Exact two-saturation modulo torsion for a supplied K28 pair.

The quantification is over exponent vectors on the actual rank-two Dirichlet
fundamental system, not over an arbitrary unknown unit.  No full unit-index or
fundamental-pair assertion is encoded. -/
def freeUnitSquareClassSpan (u : Fin 2 → (𝓞 K28Cubic.K)ˣ) : Prop :=
  ∀ f : Fin 2 → ℤ,
    ∃ e : Fin 2 → ZMod 2, ∃ ζ : (𝓞 K28Cubic.K)ˣ, ζ ∈ Units.torsion K28Cubic.K ∧
      ∃ w : (𝓞 K28Cubic.K)ˣ,
        unitRepresentativeProduct
            (rankTwoFundSystem K28Cubic.K K28_units_rank_eq_two) f *
            unitRepresentativeProduct u (binaryExponent e) = ζ * w ^ 2

/-- Dirichlet plus the explicitly supplied free two-saturation of a genuine
unit pair gives the square-class cover for `(-1,u₀,u₁)`. -/
theorem binaryUnitSquareCover_signedUnitFamily_of_freeUnitSquareClassSpan
    (u : Fin 2 → (𝓞 K28Cubic.K)ˣ) (hfree : freeUnitSquareClassSpan u) :
    binaryUnitSquareCover (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (signedUnitFamily u) := by
  classical
  intro v
  obtain ⟨⟨⟨ζ, hζ⟩, f₀⟩, hf, _⟩ := Units.exist_unique_eq_mul_prod K28Cubic.K v
  let f : Fin 2 → ℤ := fun i => f₀ (Fin.cast K28_units_rank_eq_two.symm i)
  have hprod : (∏ i, Units.fundSystem K28Cubic.K i ^ f₀ i) =
      unitRepresentativeProduct (rankTwoFundSystem K28Cubic.K K28_units_rank_eq_two) f := by
    simp only [unitRepresentativeProduct, rankTwoFundSystem, f]
    symm
    apply Fintype.prod_equiv (finCongr K28_units_rank_eq_two.symm)
      (fun i : Fin 2 => Units.fundSystem K28Cubic.K
        (Fin.cast K28_units_rank_eq_two.symm i) ^ f₀ (Fin.cast K28_units_rank_eq_two.symm i))
      (fun i : Fin (Units.rank K28Cubic.K) => Units.fundSystem K28Cubic.K i ^ f₀ i)
    intro i
    rfl
  obtain ⟨e, η, hη, w, hw⟩ := hfree f
  let c₀ : ZMod 2 := if ζ * η = 1 then 0 else 1
  let coefficients : Fin 3 → ZMod 2 := rankTwoCoefficients c₀ (e 0) (e 1)
  have hc : binaryExponent coefficients 0 =
      binaryExponent (fun _ : Unit => c₀) () := by rfl
  have hs : ζ * η * (-1 : (𝓞 K28Cubic.K)ˣ) ^ binaryExponent coefficients 0 = 1 := by
    by_cases hζη : ζ * η = 1
    · simp [hζη, c₀, coefficients, rankTwoCoefficients, binaryExponent]
    · have hζηneg : ζ * η = -1 :=
        (K28_torsion_eq_one_or_neg_one (ζ * η)
          ((Units.torsion K28Cubic.K).mul_mem hζ hη)).resolve_left hζη
      simp [hζηneg, c₀, coefficients, rankTwoCoefficients, binaryExponent]
  refine ⟨coefficients, fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) w, ?_⟩
  rw [← map_mul, ← map_pow]
  congr 1
  calc
    v * unitRepresentativeProduct (signedUnitFamily u) (binaryExponent coefficients) =
        (ζ * ∏ i, Units.fundSystem K28Cubic.K i ^ f₀ i) *
          ((-1 : (𝓞 K28Cubic.K)ˣ) ^ binaryExponent coefficients 0 *
            unitRepresentativeProduct u (binaryExponent e)) := by
      rw [hf, hprod, unitRepresentativeProduct_signedUnitFamily, ← hc]
    _ = (ζ * (-1 : (𝓞 K28Cubic.K)ˣ) ^ binaryExponent coefficients 0) *
        (unitRepresentativeProduct
            (rankTwoFundSystem K28Cubic.K K28_units_rank_eq_two) f *
          unitRepresentativeProduct u (binaryExponent e)) := by
      rw [hprod]
      ac_rfl
    _ = (ζ * (-1 : (𝓞 K28Cubic.K)ˣ) ^ binaryExponent coefficients 0) * (η * w ^ 2) := by
      rw [hw]
    _ = (ζ * η * (-1 : (𝓞 K28Cubic.K)ˣ) ^ binaryExponent coefficients 0) * w ^ 2 := by
      ac_rfl
    _ = w ^ 2 := by rw [hs, one_mul]

end
end Elkies28.K28RealUnitSquareCover

#print sig Elkies28.K28RealUnitSquareCover.K28_units_rank_eq_two
#print sig Elkies28.K28RealUnitSquareCover.K28_finrank_modTorsion
#print sig Elkies28.K28RealUnitSquareCover.K28_torsion_eq_one_or_neg_one
#print sig Elkies28.K28RealUnitSquareCover.binaryUnitSquareCover_K28_rankTwoFundSystem
#print sig Elkies28.K28RealUnitSquareCover.freeUnitSquareClassSpan
#print sig Elkies28.K28RealUnitSquareCover.binaryUnitSquareCover_signedUnitFamily_of_freeUnitSquareClassSpan

#print axioms Elkies28.K28RealUnitSquareCover.K28_units_rank_eq_two
#print axioms Elkies28.K28RealUnitSquareCover.K28_finrank_modTorsion
#print axioms Elkies28.K28RealUnitSquareCover.K28_torsion_eq_one_or_neg_one
#print axioms Elkies28.K28RealUnitSquareCover.binaryUnitSquareCover_K28_rankTwoFundSystem
#print axioms Elkies28.K28RealUnitSquareCover.unitRepresentativeProduct_signedUnitFamily
#print axioms Elkies28.K28RealUnitSquareCover.binaryUnitSquareCover_signedUnitFamily_of_freeUnitSquareClassSpan
