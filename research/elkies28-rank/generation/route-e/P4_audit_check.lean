import RouteE.IntegralGeneration
import RouteE.FinalRank
import K28Audit.AxiomCheck
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main

/-!
# Lead independent audit sheet for Route E P4 (integer ordinary-class generation)

Checks the exact target statement, the public interface of the P4 chain, and that
every key declaration depends only on `[propext, Classical.choice, Quot.sound]`.
Compiled against the built RouteE oleans.
-/

open Elkies28 RouteE

-- The exact target theorem, with the genuine original ordinary class group.
example : Function.Surjective K28OrdinaryPresentation.ordinaryPi :=
  Elkies28.RouteE.surjective_ordinaryPi_routeE

#check @Elkies28.RouteE.surjective_ordinaryPi_routeE
#print sig Elkies28.RouteE.surjective_ordinaryPi_routeE

#print sig Elkies28.RouteE.exists_classChar_of_not_surjective_ordinaryPi
#print sig Elkies28.RouteE.surjective_ordinaryPi_of_forall_classChar
#print sig Elkies28.RouteE.hsmall_of_allSmallPrimeCover
#print sig Elkies28.RouteE.completedXiERH_classQuadraticH_character_of_oai

#print sig Elkies28.RouteE.classCharacterDegree
#print sig Elkies28.RouteE.finrank_classQuadraticH_eq
#print sig Elkies28.RouteE.finrank_rat_classQuadraticH
#print sig Elkies28.RouteE.natAbs_discr_classQuadraticH_pow
#print sig Elkies28.RouteE.fieldLogDiscriminant_classQuadraticH
#print sig Elkies28.RouteE.isTotallyReal_classQuadraticH
#print sig Elkies28.RouteE.classCharacter_P_factorization
#print sig Elkies28.RouteE.card_classCharNontrivial
#print sig Elkies28.RouteE.classCharRay_apply_of_kappa_eq_one
#print sig Elkies28.RouteE.classCharRay_vonMangoldt_eq_of_small

#print sig Elkies28.RouteE.rayRealQ_eq_re_logDeriv
#print sig Elkies28.RouteE.fieldQ_eq_add_rayRealQ_of_factorization_finset
#print sig Elkies28.RouteE.fieldQ_eq_add_rayRealQ_of_factorization_prod
#print sig Elkies28.RouteE.abs_combinedCoeff_le
#print sig Elkies28.RouteE.combinedCoeff_eq_zero_of_lt
#print sig Elkies28.RouteE.abs_dirichletQ_combinedCoeff_le

#print sig Elkies28.RouteE.threePoint_classCharacter
#print sig Elkies28.RouteE.classCharacterS_eq_S
#print sig Elkies28.RouteE.classCharacterQStarS_nonneg
#print sig Elkies28.RouteE.classCharacterQStarS_le_six
#print sig Elkies28.RouteE.classCharacterQStarR_eq_dirichletQ
#print sig Elkies28.RouteE.classCharacterQStarR_tail
#print sig Elkies28.RouteE.classCharGenerationAnalyticInput
#print sig Elkies28.RouteE.no_classCharacterObstruction_501264

-- Explicit statement of the final chain endpoint.
example : Function.Surjective K28OrdinaryPresentation.ordinaryPi :=
  Elkies28.RouteE.surjective_ordinaryPi_routeE

-- Audit: only the three standard axioms.
assert_axioms_only
  Elkies28.RouteE.surjective_ordinaryPi_routeE
  Elkies28.RouteE.exists_classChar_of_not_surjective_ordinaryPi
  Elkies28.RouteE.surjective_ordinaryPi_of_forall_classChar
  Elkies28.RouteE.hsmall_of_allSmallPrimeCover
  Elkies28.RouteE.completedXiERH_classQuadraticH_character_of_oai
  Elkies28.RouteE.classCharacterDegree
  Elkies28.RouteE.finrank_classQuadraticH_eq
  Elkies28.RouteE.finrank_rat_classQuadraticH
  Elkies28.RouteE.natAbs_discr_classQuadraticH_pow
  Elkies28.RouteE.fieldLogDiscriminant_classQuadraticH
  Elkies28.RouteE.isTotallyReal_classQuadraticH
  Elkies28.RouteE.classCharacter_P_factorization
  Elkies28.RouteE.card_classCharNontrivial
  Elkies28.RouteE.classCharRay_apply_of_kappa_eq_one
  Elkies28.RouteE.classCharRay_vonMangoldt_eq_of_small

assert_axioms_only
  Elkies28.RouteE.rayRealQ_eq_re_logDeriv
  Elkies28.RouteE.fieldQ_eq_add_rayRealQ_of_factorization_finset
  Elkies28.RouteE.fieldQ_eq_add_rayRealQ_of_factorization_prod
  Elkies28.RouteE.abs_combinedCoeff_le
  Elkies28.RouteE.combinedCoeff_eq_zero_of_lt
  Elkies28.RouteE.abs_dirichletQ_combinedCoeff_le

assert_axioms_only
  Elkies28.RouteE.threePoint_classCharacter
  Elkies28.RouteE.classCharacterS_eq_S
  Elkies28.RouteE.classCharacterQStarS_nonneg
  Elkies28.RouteE.classCharacterQStarS_le_six
  Elkies28.RouteE.classCharacterQStarR_eq_dirichletQ
  Elkies28.RouteE.classCharacterQStarR_tail
  Elkies28.RouteE.classCharGenerationAnalyticInput
  Elkies28.RouteE.no_classCharacterObstruction_501264

-- Mod-two bridge corollary: integral generation implies mod-two generation.
#check @Elkies28.RouteE.surjective_ordinaryPiModTwo_of_surjective_ordinaryPi
#print sig Elkies28.RouteE.surjective_ordinaryPiModTwo_of_surjective_ordinaryPi
#print sig Elkies28.RouteE.surjective_ordinaryPiModTwo_routeE
example : Function.Surjective (K28OrdinarySemanticCompat.ordinaryPiModTwo
    K28OrdinaryPresentation.ordinaryPrime) :=
  Elkies28.RouteE.surjective_ordinaryPiModTwo_routeE
assert_axioms_only
  Elkies28.RouteE.surjective_ordinaryPiModTwo_of_surjective_ordinaryPi
  Elkies28.RouteE.surjective_ordinaryPiModTwo_routeE

-- Confirm the previous E0/E2/E4 endpoints remain present and audited.
assert_axioms_only OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
#print axioms Elkies28.RouteE.hgen_routeE_unconditional
#print axioms Elkies28.RouteE.rank_elkies28_of_routeE_unconditional
