# Historical PARI flag-1 report: exact scope

## Conclusion

The pre-deletion report at
`845543ff^:research/elkies28-rank/checks/PariQuotientCertification/Report.md`
supplies **no actual K28 ordinary mod-square rank upper bound** and no K28
class-group quotient certificate. Its K28 conclusion is conditional: *if* PARI
returned `bnfcertify(bnf,1)=1` for a computed finite group `H`, then the true
ordinary class group `C` would be a quotient of `H`, hence
`r_2(C) <= r_2(H)`. No such K28 `H`, return value, cycle structure, or 2-rank
is supplied.

The report expressly says “No K28 run was attempted” and, later, “No K28
`bnfinit` ... was used.” Thus the ledger's “true class group quotient” phrase
must not be read as an arithmetic result for Elkies28.

## Exact certificate versus controls and heuristics

- **Exact flag-1 certificate, if actually returned:** PARI 2.17.3 certifies that
  `C` is a quotient of the computed `H`, without GRH. A surjection induces
  `H/2H -> C/2C`, so this would give the desired *direction* for a rank upper
  bound. It does not prove `H=C`, class number, regulator, or units.
- **Unit certification:** flag 1 returns before the unit-certification phase;
  therefore its hypothetical class-group quotient statement does not depend on
  a full unit certificate. This omission is not itself a defect in that
  one-sided implication, but it also supplies no units or regulator.
- **What was actually executed:** only abstract controls on other fields,
  including `Q(sqrt(10))` and `Q(sqrt(-23))`. Full `bnfcertify(...,0)` in those
  controls concerns their toy class/unit data, not K28. They do not instantiate
  `H` or establish any inequality for K28.
- **Heuristic/conditional data:** an uncertified `bnfinit` answer, or a
  conditional `bnf.cyc`, would not be a quotient certificate. The historical
  report supplies neither for K28 in any event.

## Missing arithmetic and non-generation consequence

For K28, flag 1 would still call `bnftestprimes` through the unconditional
**Zimmert class-generation bound**. The report establishes no feasible bounded
completion of that exhaustive test. It gives no certified prime-ideal
coverage, no relation calculation for a K28 candidate group, and no actual
ordinary mod-square generation theorem.

Its odd-power observation is only the finite-group equivalence, for a subgroup
`B <= C`:

`B -> C/2C` is surjective iff every class has an odd multiple in `B`.

Taking `B` to be the retained-prime subgroup therefore restates the original
missing generation input; it does not bypass it. In particular, the known
lower bound `20 <= r_2(C)` together with the relation-matrix statement
`dim(range ordinaryPiModTwo) <= 20` does not prove equality or surjectivity.
An actual certificate `H ->> C` with independently computed `r_2(H)` would be
additional arithmetic, and none exists in this historical artifact.

Original source reviewed:
`research/elkies28-rank/checks/PariQuotientCertification/Report.md` as stored
in the parent of commit `845543ff` (deleted from the current tree).
