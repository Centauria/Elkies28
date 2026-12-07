/- Integer-rank functoriality for units, and its actual Elkies S-unit use. -/
import UnitSquareRank

open Polynomial NumberField WeierstrassCurve IsDedekindDomain

namespace Elkies28.UnitSquares

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A ring equivalence gives an additive equivalence of the unit groups. -/
noncomputable def additiveUnitsEquiv (e : R ≃+* S) : Additive Rˣ ≃+ Additive Sˣ :=
  (Units.mapEquiv e.toMulEquiv).toAdditive

/-- The ordinary integral unit rank is invariant under ring equivalence. -/
theorem finrank_units_ringEquiv (e : R ≃+* S) :
    Module.finrank ℤ (Additive Rˣ) = Module.finrank ℤ (Additive Sˣ) :=
  (AddEquiv.toIntLinearEquiv (additiveUnitsEquiv e)).finrank_eq

#print axioms Elkies28.UnitSquares.additiveUnitsEquiv
#print axioms Elkies28.UnitSquares.finrank_units_ringEquiv

end

end Elkies28.UnitSquares

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField

noncomputable section

local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

/-- Given the actual ring identification (proved separately, not assumed
globally), the normalized factor's ordinary integral unit rank is two. -/
theorem factor_unit_rank_eq_two_of_ringEquiv_K28
    (e : ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor ≃+*
      𝓞 K28Cubic.K) :
    Module.finrank ℤ (Additive
      (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)ˣ) = 2 := by
  calc
    Module.finrank ℤ (Additive
        (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)ˣ) =
        Module.finrank ℤ (Additive (𝓞 K28Cubic.K)ˣ) :=
      Elkies28.UnitSquares.finrank_units_ringEquiv e
    _ = NumberField.Units.rank K28Cubic.K := NumberField.Units.finrank_eq K28Cubic.K
    _ = 2 := Elkies28.BKUnits.units_rank_eq_two K28Cubic.finrank_K

/-- After the ring-equivalence input, the only unit-space obstruction left is
the literal 26-place cardinality. -/
theorem dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_ncard
    (e : ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor ≃+*
      𝓞 K28Cubic.K)
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26) :
    dimE28UnitSquare = 29 :=
  dimE28UnitSquare_eq_29_of_unit_rank_and_ncard
    (factor_unit_rank_eq_two_of_ringEquiv_K28 e) hcard

/-- Equivalent fibre-sum form, retaining the original normalized bad-prime
set and the original factor ring throughout. -/
theorem dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_fibre_sum
    (e : ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor ≃+*
      𝓞 K28Cubic.K)
    (hsum : letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
      ∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ),
        Nat.card {w : HeightOneSpectrum
          (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) //
          w.under (𝓞 ℚ) = v} = 26) :
    dimE28UnitSquare = 29 :=
  dimE28UnitSquare_eq_29_of_unit_rank_and_fibre_sum
    (factor_unit_rank_eq_two_of_ringEquiv_K28 e) hsum

#print axioms Elkies28.E28Norm.factor_unit_rank_eq_two_of_ringEquiv_K28
#print axioms Elkies28.E28Norm.dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_ncard
#print axioms Elkies28.E28Norm.dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_fibre_sum

end

end Elkies28.E28Norm
