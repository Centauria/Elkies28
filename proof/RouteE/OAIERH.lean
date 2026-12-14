import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import RouteE.ERHCompletedBridge
import RouteE.FinalGeneration
import K28Audit.AxiomCheck

/-!
# Route E0: unconditional ERH for the Route E fields from the ported OpenAI proof

The ported OpenAI theorem
`OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine` produces,
for every number field `F`, an entire function `g` which agrees with
`(s - 1) ζ_F(s)` on `Re s > 1` and has all zeros in the open strip on the
critical line.  This is exactly the `EntireERHWitness` consumed by the Route E
bridge `P_ne_zero_of_entire_erh_witness`.

Combining this with the E2 analytic assembly (`RouteE.FinalGeneration`) and the
proved E3 retained-prime coverage gives unconditional generation of the
ordinary class group modulo squares below `501264`, and unconditional
surjectivity of the produced ordinary mod-two map.
-/

open NumberField IsDedekindDomain
open scoped NumberField

namespace Elkies28.RouteE

noncomputable section

local instance oaiErhAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
  (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- The ported OpenAI ERH theorem packaged as an `EntireERHWitness`. -/
noncomputable def entireERHWitness_of_oai (F : Type) [Field F] [NumberField F] :
    EntireERHWitness F :=
  let h := OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine F
  let g := Classical.choose h
  have hspec := Classical.choose_spec h
  ⟨g, hspec.1, hspec.2.2.1, hspec.2.2.2⟩

/-- Unconditional completed-xi ERH for the K28 cubic field. -/
theorem completedXiERH_K28_of_oai : CompletedXiERH K28Cubic.K :=
  CompletedXiERH_K28_of_witness (entireERHWitness_of_oai K28Cubic.K)

/-- Unconditional completed-xi ERH for the rational field. -/
theorem completedXiERH_rat_of_oai : CompletedXiERH ℚ :=
  CompletedXiERH_rat_of_witness (entireERHWitness_of_oai ℚ)

/-- Unconditional completed-xi ERH for every quadratic field selected by an
obstruction. -/
theorem completedXiERH_classQuadraticH_of_oai {T : ℕ} (O : QuadraticObstruction T) :
    CompletedXiERH (K28Backward.classQuadraticH O.κ) :=
  CompletedXiERH_classQuadraticH_of_witness O
    (entireERHWitness_of_oai (K28Backward.classQuadraticH O.κ))

/-- Unconditional generation of the BDF factor base modulo squares at
`T = 501264 = 708²`. -/
theorem twoSpan_smallPrimeClasses_501264_unconditional :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K 501264) = ⊤ :=
  twoSpan_smallPrimeClasses_501264_of_ERH
    completedXiERH_K28_of_oai completedXiERH_rat_of_oai
    (fun O => completedXiERH_classQuadraticH_of_oai O)

/-- Unconditional surjectivity of the actual produced ordinary mod-two map,
using the proved retained-prime coverage theorem. -/
theorem hgen_routeE_unconditional :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) :=
  hgen_of_ERH completedXiERH_K28_of_oai completedXiERH_rat_of_oai
    (fun O => completedXiERH_classQuadraticH_of_oai O)

#print sig entireERHWitness_of_oai
#print sig completedXiERH_K28_of_oai
#print sig completedXiERH_rat_of_oai
#print sig completedXiERH_classQuadraticH_of_oai
#print sig twoSpan_smallPrimeClasses_501264_unconditional
#print sig hgen_routeE_unconditional

assert_axioms_only entireERHWitness_of_oai
assert_axioms_only completedXiERH_K28_of_oai
assert_axioms_only completedXiERH_rat_of_oai
assert_axioms_only completedXiERH_classQuadraticH_of_oai
assert_axioms_only twoSpan_smallPrimeClasses_501264_unconditional
assert_axioms_only hgen_routeE_unconditional

end
end Elkies28.RouteE

