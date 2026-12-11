import K28ExactCRTIndex
import K28RightKernelBounds
import K28Audit.AxiomCheck

/-!
# Actual signed parity rank

This is only the actual mod-two arithmetic of `FullData.A`.  It does not infer
finiteness or an index of the integral row quotient.  Finiteness and the global
upper index remain separate inputs.  No new row scan is required here: the
existing full signed row certificate and its small minor already give the
entire binary right kernel.
-/
namespace Elkies28.K28ActualParity

open Elkies28.K28TwoLocal
open Elkies28.K28IntegralKernelObstruction
open Elkies28.K28ModFourConsequence
open Elkies28.K28SelectedRowLattice
open scoped Matrix BigOperators

/-- Exact row rank over `ZMod 2`, from the already checked literal right kernel
and the already checked lower row-rank certificate. -/
theorem fullMatrix_rank : Amod.rank = 92618 := by
  have hd := LinearMap.finrank_range_add_finrank_ker Amod.mulVecLin
  rw [ker_eq_Nrange, Nrange_finrank,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  change Amod.rank + 20 = 92638 at hd
  omega

/-- The twenty-dimensional binary quotient, without an integral finite-index
assumption. -/
theorem modTwoQuotient_card :
    Nat.card (ModTwoQuotient FullData.A) = 2 ^ 20 := by
  rw [K28FiniteTwoIndex.modTwoQuotient_card_of_rank, fullMatrix_rank,
    Fintype.card_fin]

/-- The determinant-bound index route with its actual parity proof discharged.
The selected-minor and primitive-relation data remain explicit hypotheses; this
is not an assertion that external determinant data have been imported. -/
theorem presented_card_of_det_lt
    (s : Fin 92638 → Fin 149155) (r : Fin 149155)
    {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (selectedMatrix s).det ≠ 0)
    (hrel : Matrix.vecMul c (selectedMatrix s) = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d)
    (hb : (selectedMatrix s).det.natAbs < 2 ^ 21 * d.natAbs) :
    Nat.card Presented = 2 ^ 20 :=
  K28ExactCRTIndex.presented_card_of_det_lt s r hB hrel hprimitive hd fullMatrix_rank hb

#print sig fullMatrix_rank
#print sig modTwoQuotient_card
#print sig presented_card_of_det_lt
#print axioms fullMatrix_rank
#print axioms modTwoQuotient_card
#print axioms presented_card_of_det_lt
assert_axioms_only fullMatrix_rank modTwoQuotient_card presented_card_of_det_lt

end Elkies28.K28ActualParity
