import K28RetainedColumns
import K28OrdinaryPresentation
import K28UniversalPrincipalRelations
import K28OrdinaryRankBridge
import K28LiteralRowKernelCriterion

open NumberField
open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28OrdinaryDataLink

/-- The complete retained family uses precisely the accepted indexing. -/
theorem ordinaryPrime_eq_rawPrime_keep (j : Fin 92638) :
    ordinaryPrime j = rawPrime (FullData.keep j) := rfl

/-- The universal principal-relation map is exactly the full ordinary map. -/
theorem ordinaryPi_eq_finitePi :
    Elkies28.K28UniversalPrincipalRelations.finitePi ordinaryPrime = ordinaryPi := by
  exact Elkies28.K28UniversalPrincipalRelations.finitePi_eq_proj ordinaryPrime

/-- The semantic/rank bridge and the producer use one ordinaryPi, not two
isomorphic substitutes. -/
theorem ordinaryPi_eq_rankBridgePi :
    Elkies28.K28OrdinaryRankBridge.ordinaryPi ordinaryPrime = ordinaryPi := rfl

/-- The literal row-exactness criterion is now stated on the produced ordinaryPi;
its two hypotheses are still genuine open arithmetic inputs. -/
theorem literal_kernel_criterion_on_producedFamily
    (hrows : ∀ i, ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective ordinaryPi) :
    Elkies28.K28IntegralKernelObstruction.fullMatrixRelations = LinearMap.ker ordinaryPi ↔
      Nat.card ((Elkies28.K28IntegralKernelObstruction.OrdinaryCoordinates) ⧸
        Elkies28.K28IntegralKernelObstruction.fullMatrixRelations) =
      Nat.card Elkies28.K28IntegralKernelObstruction.OrdinaryClassGroup28 := by
  exact Elkies28.K28IntegralKernelObstruction.literal_fullMatrix_kernel_eq_ker_iff_class_card
    ordinaryPi hrows hpi

#print sig ordinaryPi_eq_finitePi
#print sig ordinaryPi_eq_rankBridgePi
#print sig literal_kernel_criterion_on_producedFamily
#print axioms ordinaryPrime_eq_rawPrime_keep
#print axioms ordinaryPi_eq_finitePi
#print axioms ordinaryPi_eq_rankBridgePi
#print axioms literal_kernel_criterion_on_producedFamily

end Elkies28.K28OrdinaryDataLink
