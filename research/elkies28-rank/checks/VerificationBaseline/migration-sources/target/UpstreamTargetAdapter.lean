import RealSignClosure
import FormalConjectures.Wikipedia.EllipticCurveRank

open Module (finrank)
open scoped BigOperators
open Polynomial WeierstrassCurve IsDedekindDomain

namespace Elkies28.RealSignClosure

noncomputable section

open Elkies28.RealDescent Elkies28.NormalFactor SelmerUnitClass NumberField
open Elkies28.DerivativeWitness

local instance : Fact (Irreducible ElkiesDescent.e28Normal.f) :=
  ⟨Elkies28.E28Norm.e28Normal_f_irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) Elkies28.E28Norm.e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) Elkies28.E28Norm.e28Factor)
    (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance (p : ElkiesDescent.e28Normal.f.Factors) :
    Finite (ClassGroup (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)) :=
  NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))

local instance (p : ElkiesDescent.e28Normal.f.Factors) :
    IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
  NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))

/-- The conditional existing proof, with its conclusion obtained literally from
the untouched upstream target declaration's type. The upstream proof is never
used. This is NOT the unconditional `rank_elkies28` theorem. -/
theorem rank_elkies28_eq_28_of_localized_class13_upstreamTargetType
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) ≤ 13) :
    type_of% @EllipticCurveRank.WeierstrassCurve.rank_elkies28 :=
  rank_elkies28_eq_28_of_localized_class13 hg

#print rank_elkies28_eq_28_of_localized_class13_upstreamTargetType
#print axioms rank_elkies28_eq_28_of_localized_class13_upstreamTargetType
#print axioms rank_elkies28_eq_28_of_localized_class13
#print axioms OMA.solution
-- These are the only upstream objects needed to form and prove the local result.
#print axioms EllipticCurveRank.WeierstrassCurve.elkies28
#print axioms EllipticCurveRank.WeierstrassCurve.Δ_elkies28
#print axioms EllipticCurveRank.WeierstrassCurve.elkies28IsElliptic
-- Existing ambient upstream input, reported separately and never a deliverable:
#check @EllipticCurveRank.WeierstrassCurve.rank_elkies28
#print EllipticCurveRank.WeierstrassCurve.rank_elkies28
#print axioms EllipticCurveRank.WeierstrassCurve.rank_elkies28

end
end Elkies28.RealSignClosure
