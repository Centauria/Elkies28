import New.Congruences.FirstOrder.OddClasses

/-!
# A trust-boundary control for the odd-only strong Brumer--Stark predicate

`New.OddPart.StrongBrumerStarkStatement` is intentionally guarded by `ℓ ≠ 2`.
Consequently the predicate itself is vacuous at `ℓ = 2`.  This theorem is not
an annihilation result and is not evidence for DKSW's away-from-two input; it
makes that scope restriction kernel-visible so the guarded predicate cannot
be miscounted in the source DAG.
-/

noncomputable section
open New NumberField New.OddPart

namespace DKSWAudit

private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩

/-- The odd-only `StrongBrumerStarkStatement` carries no dyadic content.
This is a negative scope control, not a proof of strong Brumer--Stark at two. -/
theorem strongBrumerStarkStatement_two_is_vacuous
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] (b : ℕ) :
    StrongBrumerStarkStatement 2 E b := by
  intro h
  exact (h rfl).elim

#print axioms strongBrumerStarkStatement_two_is_vacuous

end DKSWAudit
