import K28Audit.AxiomCheck
import K28Audit.Core
import K28Audit.CharacterInputs
import K28Audit.Frobenius
import K28Audit.Independence
import K28Audit.DimTwo

/-!
# The complete K28 audit: axiom check of every public conclusion

This module imports every audited sub-proposition and then *fails the build*
unless each of them depends only on `propext`, `Classical.choice` and
`Quot.sound`.  Building this single module is therefore a machine check of the
whole delivery:

```text
lake build K28Audit.All
```

The audited content, one module each:

| module | content |
| --- | --- |
| `K28Audit.Core` | the real objects (`W`, the three actual classes, the two-torsion quotient) and the upper bound `dim W ≤ 2` |
| `K28Audit.CharacterInputs` | the two actual Kummer witnesses: nonzero, totally positive, all non-small valuations even, all small places local squares |
| `K28Audit.Frobenius` | actual `χ110 = (1,0,1)` and `χ101 = (1,1,0)` on `(20650099, P1, P2)` |
| `K28Audit.Independence` | the two functionals are jointly surjective on `F₂²`, hence `2 ≤ dim W`, and with the upper bound `dim W = 2` |
| `K28Audit.DimTwo` | the final strict equality together with both evaluation patterns |
-/

open scoped NumberField BigOperators Pointwise
open NumberField IsDedekindDomain

namespace K28Audit
namespace All

/-! ### Real objects and the upper bound -/

assert_axioms_only K28Audit.Core.largeRamifiedW_eq_span
assert_axioms_only K28Audit.Core.classes_sum_eq_zero
assert_axioms_only K28Audit.Core.class_two_eq_add
assert_axioms_only K28Audit.Core.upperBound

/-! ### The two actual Kummer witnesses and their proved inputs -/

assert_axioms_only K28Audit.CharacterInputs.chi110_integral_ne_zero
assert_axioms_only K28Audit.CharacterInputs.chi101_integral_ne_zero
assert_axioms_only K28Audit.CharacterInputs.chi110Unit_totallyPositive
assert_axioms_only K28Audit.CharacterInputs.chi101Unit_totallyPositive
assert_axioms_only K28Audit.CharacterInputs.chi110_even_off_small
assert_axioms_only K28Audit.CharacterInputs.chi101_even_off_small
assert_axioms_only K28Audit.CharacterInputs.chi110_allSmallSquares
assert_axioms_only K28Audit.CharacterInputs.chi101_allSmallSquares
assert_axioms_only K28Audit.CharacterInputs.chi110_hsq
assert_axioms_only K28Audit.CharacterInputs.chi101_hsq

/-! ### Actual Frobenius evaluations -/

assert_axioms_only K28Audit.Frobenius.actual_bits_chi110
assert_axioms_only K28Audit.Frobenius.actual_bits_chi101
assert_axioms_only K28Audit.Frobenius.rows_independent

/-! ### Independence, then the strict equality -/

assert_axioms_only K28Audit.Independence.pairFunctional
assert_axioms_only K28Audit.Independence.pair_wOne
assert_axioms_only K28Audit.Independence.pair_wTwo
assert_axioms_only K28Audit.Independence.pairFunctional_surjective
assert_axioms_only K28Audit.Independence.two_le_finrank
assert_axioms_only K28Audit.Independence.dimW_eq_two

/-! ### The two actual functionals and their evaluations -/

assert_axioms_only K28Audit.DimTwo.chi110_eval
assert_axioms_only K28Audit.DimTwo.chi101_eval
assert_axioms_only K28Audit.DimTwo.chi110_ne_chi101
assert_axioms_only K28Audit.DimTwo.dimW_eq_two
assert_axioms_only K28Audit.DimTwo.dimW_eq_two_and_patterns

/-! ### The underlying proof-source declarations, audited directly -/

assert_axioms_only Elkies28.K28Final.chi110_actualFunctional
assert_axioms_only Elkies28.K28Final.chi101_actualFunctional
assert_axioms_only Elkies28.K28Final.chi110_actual_eval
assert_axioms_only Elkies28.K28Final.chi101_actual_eval
assert_axioms_only Elkies28.K28Final.dimW_eq_two
assert_axioms_only Elkies28.LargeRamifiedUpperBound.finrank_largeRamifiedW_le_two

end All
end K28Audit
