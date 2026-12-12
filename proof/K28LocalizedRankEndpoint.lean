/-
The recovered B0 endpoint, on the actual FullData-localized class group.
Only the displayed strict upward bound is assumed.  The real two-embedding
character and every norm/unit/fibre input are proved in the imported modules;
the lower bound is the separately checked OMA.solution.
-/
import K28RealSignClosure
import K28LocalizedDimensionBridge

open Polynomial WeierstrassCurve IsDedekindDomain SelmerUnitClass

namespace Elkies28.K28LocalizedRankEndpoint
set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
open scoped NumberField
open Elkies28.NormalFactor
open Elkies28.FactorRingTransport
open SelmerUnitClass

noncomputable section

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) Elkies28.E28Norm.e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) Elkies28.E28Norm.e28Factor)
    (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- Upper bound after filling all inputs except the actual localized class rank. -/
theorem rank_elkies28_le_28_of_localized_class13
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) ≤ 13) :
    Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ 28 :=
  Elkies28.RealSignClosure.rank_elkies28_le_28_of_localized_class13 hg

theorem rank_of_localized
    (hg : classTorsionRank2
      (Elkies28.LargeRamifiedFactorCover.fullPlaces.integer FactorField) ≤ 13) :
    Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  Elkies28.RealSignClosure.rank_elkies28_eq_28_of_localized_class13 hg
/-- Exact B0 statement. This is not an unconditional arithmetic bound on `g_S`:
the genuine strict upper bound `g_S ≤ 13` is the sole remaining hypothesis. -/
theorem rank_elkies28_of_localized_class13
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) ≤ 13) :
    Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  le_antisymm (rank_elkies28_le_28_of_localized_class13 hg) OMA.solution

#print axioms Elkies28.K28LocalizedRankEndpoint.rank_elkies28_le_28_of_localized_class13
#print axioms Elkies28.K28LocalizedRankEndpoint.rank_elkies28_of_localized_class13
#print axioms Elkies28.K28LocalizedRankEndpoint.rank_of_localized
#print sig Elkies28.K28LocalizedRankEndpoint.rank_of_localized
#print axioms OMA.solution

end
end Elkies28.K28LocalizedRankEndpoint
