import New.Congruences.FirstOrder.CyclicLayerRibetIndex
import CuspidalIrreducibility

/-!
# The general Ribet producer on the actual layer Selmer module

This closes the unused last algebraic consumer in `RibetLayerPresentation`: the
integral Ribet equality implies membership of the original signed Stickelberger
polynomial in the Fitting ideal of the actual Selmer module.  There is no odd-prime
guard.  Global compact Hecke data, auxiliary ordinary flags, and the cofinal cusp
congruence remain hypotheses; target irreducibility is derived from cuspidality.
-/

noncomputable section

namespace New.OddPart.SelmerLayer.LayerRibetDatum

open New NumberField Polynomial New.BrumerStark ERH.DKRibet
open New.OddPart New.OddPart.SelmerLayer

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]
  (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)

/-- General (including dyadic) Selmer Fitting membership on the original layer.
The only global Galois inputs are the compact family and auxiliary ordinary flags;
no `StabilizedIrreducibilityInput` and no `p ≠ 2` implication guard is present. -/
theorem polynomial_mem_fitt_of_global_of_localized_cusp
    (A : D.ConeArithmetic M) (cusp : (D.integralIndexOfCone M A).CuspCongruence)
    (G : StabilizedGlobalInput (maximalRealSubfield E) p)
    (ord : StabilizedOrdinaryInput _ _ G) :
    D.polynomial ∈ New.Selmer.fitt ℤ_[p][X] D.selmer ⊔
      Ideal.span {(X ^ D.order - 1 : ℤ_[p][X])} := by
  exact M.mem_fitt D.polynomial D.eval_polynomial
    ((D.integralIndexOfCone M A).ideal_eq_of_global_of_localized_cusp cusp G ord)

#print axioms polynomial_mem_fitt_of_global_of_localized_cusp

end New.OddPart.SelmerLayer.LayerRibetDatum
end
