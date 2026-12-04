/-
The verified actual-factor ring equivalence reduces hU to the single literal
26-place calculation.  That calculation is deliberately left as an explicit
hypothesis; no external GRH/PARI enumeration is asserted here.
-/
import PrimeAboveFibres
import FactorRingTransport
import NormUnitClosingAdapter

open Polynomial NumberField WeierstrassCurve IsDedekindDomain

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField
open Elkies28.FactorRingTransport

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

/-- The actual factor integral closure has ordinary integral unit rank two. -/
theorem actual_factor_unit_rank_eq_two :
    Module.finrank ℤ (Additive
      (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)ˣ) = 2 :=
  factor_unit_rank_eq_two_of_ringEquiv_K28 factorIntegersRingEquiv_K28

/-- `hU = 29` is now reduced, on the actual objects, only to the literal
26-place cardinality. -/
theorem dimE28UnitSquare_eq_29_of_actual_ncard
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26) :
    dimE28UnitSquare = 29 :=
  dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_ncard
    factorIntegersRingEquiv_K28 hcard

/-- Since the ordinary unit rank is now proved, the remaining numerical input
is not merely sufficient but exactly equivalent to the unit-space assertion. -/
theorem actual_ncard_eq_26_iff_dimE28UnitSquare_eq_29 :
    (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26 ↔
      dimE28UnitSquare = 29 := by
  constructor
  · exact dimE28UnitSquare_eq_29_of_actual_ncard
  · intro hU
    have h := dimE28UnitSquare_eq_rank_add_ncard
    rw [actual_factor_unit_rank_eq_two, hU] at h
    omega

/-- Literal `under`-fibre sum version. -/
theorem dimE28UnitSquare_eq_29_of_actual_fibre_sum
    (hsum : letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
      ∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ),
        Nat.card {w : HeightOneSpectrum
          (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) //
          w.under (𝓞 ℚ) = v} = 26) :
    dimE28UnitSquare = 29 :=
  dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_fibre_sum
    factorIntegersRingEquiv_K28 hsum

/-- Ideal-decomposition version.  Proving 26 distinct primes above the twelve
bad rational primes, with no others, is precisely sufficient to discharge the
remaining hypothesis; the numerical sum itself is not proved in this module. -/
theorem dimE28UnitSquare_eq_29_of_actual_primesOver_sum
    (hsum : letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
      ∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ),
        Nat.card (v.1.asIdeal.primesOver
          (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)) = 26) :
    dimE28UnitSquare = 29 :=
  dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_primesOver_sum
    factorIntegersRingEquiv_K28 hsum

/-- Conditional original-goal consumer.  Unlike the former three-input
interface, the unit-space premise has been reduced here to the literal 26-place
count.  The norm-image lower bound and localized class rank upper bound remain
exactly as in `NormUnitClosingAdapter`; none is asserted unconditionally. -/
theorem rank_elkies28_eq_28_of_actual_ncard_and_localized_data
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26)
    (him : 13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor)
      (FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor))
    (hg : e28LocalizedClassRank ≤ 12) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  rank_elkies28_eq_28_of_localized_data
    (dimE28UnitSquare_eq_29_of_actual_ncard hcard) him hg

#print axioms Elkies28.E28Norm.actual_factor_unit_rank_eq_two
#print axioms Elkies28.E28Norm.dimE28UnitSquare_eq_29_of_actual_ncard
#print axioms Elkies28.E28Norm.actual_ncard_eq_26_iff_dimE28UnitSquare_eq_29
#print axioms Elkies28.E28Norm.dimE28UnitSquare_eq_29_of_actual_fibre_sum
#print axioms Elkies28.E28Norm.dimE28UnitSquare_eq_29_of_actual_primesOver_sum
#print axioms Elkies28.E28Norm.rank_elkies28_eq_28_of_actual_ncard_and_localized_data

end

end Elkies28.E28Norm
