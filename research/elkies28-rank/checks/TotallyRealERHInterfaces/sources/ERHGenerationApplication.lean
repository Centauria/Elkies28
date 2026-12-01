import Mathlib

/-!
# Exact linear-algebra interface for the BDF/KSW localized class-rank step

The number-field input must supply a surjective `F2`-linear map from the
small-localized square-class space to the full-localized one whose kernel is
exactly the span `W` of the three large ramified classes.  Merely knowing
`finrank W = 2` without this exactness statement is not an input to either
theorem below.
-/

namespace Elkies28.ERHAudit

/-- If `W` has dimension two in a space of dimension at most 15, its quotient
has dimension at most 13. -/
theorem finrank_quotient_le_thirteen_of_finrank_le_fifteen
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (W : Submodule (ZMod 2) V)
    (hV : Module.finrank (ZMod 2) V ≤ 15)
    (hW : Module.finrank (ZMod 2) W = 2) :
    Module.finrank (ZMod 2) (V ⧸ W) ≤ 13 := by
  have hdim := W.finrank_quotient_add_finrank (R := ZMod 2)
  omega

/-- Surjective-map form of the preceding theorem.  This is the exact algebraic
criterion needed for the localization step: the large-prime span is the whole
kernel, not just a subspace of it. -/
theorem finrank_le_thirteen_of_surjective_of_ker_eq
    {V Q : Type*} [AddCommGroup V] [AddCommGroup Q]
    [Module (ZMod 2) V] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) V]
    (q : V →ₗ[ZMod 2] Q) (hq : Function.Surjective q)
    (W : Submodule (ZMod 2) V) (hker : LinearMap.ker q = W)
    (hV : Module.finrank (ZMod 2) V ≤ 15)
    (hW : Module.finrank (ZMod 2) W = 2) :
    Module.finrank (ZMod 2) Q ≤ 13 := by
  rw [← (q.quotKerEquivOfSurjective hq).finrank_eq, hker]
  exact finrank_quotient_le_thirteen_of_finrank_le_fifteen W hV hW

#print axioms Elkies28.ERHAudit.finrank_quotient_le_thirteen_of_finrank_le_fifteen
#print axioms Elkies28.ERHAudit.finrank_le_thirteen_of_surjective_of_ker_eq

end Elkies28.ERHAudit
