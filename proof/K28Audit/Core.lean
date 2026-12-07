import K28LargeRamifiedW
import K28LargeRamifiedUpperBound
import K28LargeRamifiedDimTwo

/-!
# Audit pin: the real objects and the already-proved upper bound

This file adds no hypothesis and no new mathematical input.  It re-states, with
fully expanded types, the actual K28 objects used by the main statement:

* the genuine class group of the small-localized integer ring of the K28 cubic
  field, modulo its two-torsion quotient (`ModTwoClassGroup`);
* the three classes of the actual large ramified prime ideals
  (`20650099`, `P1`, `P2`) and the span `W` they generate;
* the two structural relations among those three real classes;
* the proved upper bound `dim W ≤ 2`.
-/

open scoped NumberField BigOperators Pointwise
open NumberField IsDedekindDomain

namespace K28Audit
namespace Core

noncomputable section

/-- The real mod-two quotient of the small-localized class group of `K28Cubic.K`. -/
abbrev ModTwoClassGroup := Elkies28.LargeRamifiedDimTwo.ModTwoClassGroup

/-- `W` really is the `F₂`-span of the three actual large ramified classes. -/
theorem largeRamifiedW_eq_span :
    Elkies28.LargeRamifiedFactorCover.largeRamifiedW =
      Submodule.span (ZMod 2)
        (Set.range Elkies28.LargeRamifiedFactorCover.largeRamifiedClass) := rfl

/-- Type pin: `W` is a submodule of the real mod-two class group. -/
example : Submodule (ZMod 2) ModTwoClassGroup :=
  Elkies28.LargeRamifiedFactorCover.largeRamifiedW

/-- Type pin: the three classes are indexed by `Fin 3` in the order
`(20650099, P1, P2)`. -/
example : Fin 3 → ModTwoClassGroup :=
  Elkies28.LargeRamifiedFactorCover.largeRamifiedClass

/-- The three real classes sum to zero over `F₂`. -/
theorem classes_sum_eq_zero :
    Elkies28.LargeRamifiedFactorCover.largeRamifiedClass 0 +
      Elkies28.LargeRamifiedFactorCover.largeRamifiedClass 1 +
      Elkies28.LargeRamifiedFactorCover.largeRamifiedClass 2 = 0 :=
  Elkies28.LargeRamifiedUpperBound.largeRamifiedClass_sum_eq_zero

/-- Hence the third real class is the sum of the first two. -/
theorem class_two_eq_add :
    Elkies28.LargeRamifiedFactorCover.largeRamifiedClass 2 =
      Elkies28.LargeRamifiedFactorCover.largeRamifiedClass 0 +
        Elkies28.LargeRamifiedFactorCover.largeRamifiedClass 1 :=
  Elkies28.LargeRamifiedUpperBound.largeRamifiedClass_two_eq_add

/-- The already-proved real upper bound `dim W ≤ 2`. -/
theorem upperBound :
    Module.finrank (ZMod 2) Elkies28.LargeRamifiedFactorCover.largeRamifiedW ≤ 2 :=
  Elkies28.LargeRamifiedUpperBound.finrank_largeRamifiedW_le_two

#print sig largeRamifiedW_eq_span
#print sig classes_sum_eq_zero
#print sig class_two_eq_add
#print sig upperBound
#print sig Elkies28.LargeRamifiedFactorCover.largeRamifiedW
#print sig Elkies28.LargeRamifiedFactorCover.largeRamifiedClass
#print sig Elkies28.LargeRamifiedUpperBound.finrank_largeRamifiedW_le_two

end

end Core
end K28Audit
