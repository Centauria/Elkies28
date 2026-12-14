# Ordinary Kummer radicals: the ideal-class correction

## Proved component

`proof/K28QuadraticIdealCorrection.lean` derives the half-ideal correction of
an ordinary quadratic ideal-class character's Kummer radical. It is not an
S-unit or class-generation theorem.

The principal new statement is
`Elkies28.K28QuadraticIdealCorrection.exists_twoTorsion_correction_of_classCharacter`.
For an arbitrary embedded number field, an ordinary quadratic class character
`κ`, a radical `α` generating its fixed field, and a nonzero field element `a`
with `α² = a`, it constructs an invertible fractional ideal `J` satisfying

```
(a) = J²,    (ClassGroup.mk K J)² = 1.
```

The construction does not assume or conclude that `J` is principal. Principality
can be tested independently with the existing
`K28ClassTwoTorsionBridge.principal_iff_unitTimesFieldSquare_of_spanSingleton_eq_sq`.
A unit representative only exists after that separate ideal-class condition is
supplied.

## Actual proof mechanism

- `halfExponents` halves the signed exponents of a finitely supported exponent
  function (with their usual integer `/ 2`, justified by parity).
- `exists_fractionalIdeal_sq_of_even_principalExponents` uses the real
  `FractionalIdeal.factorization` multiplicative equivalence. The target is
  explicitly wrapped by `Multiplicative.ofAdd`; the proof applies the
  factorization equivalence in both directions, then multiplicativity at the
  exponent `2`. No ordinary prime factor base needs to generate the full class
  group for this construction.
- `even_principalExponents_of_even_valuation` connects finite-place valuation
  parity to signed ideal exponents through
  `SUnitGroup.valuation_eq_exp_neg_count`. The valuation logarithm is the
  negative ideal exponent; `neg_neg` and `Even.neg` finish the transfer.
- The class-character application supplies parity at **every** finite place via
  the already checked `even_valuation_of_classCharacter_all_places`, including
  dyadic places, and applies `ClassGroup.mk_toPrincipalIdeal` to show that the
  square-root divisor is two-torsion.

The field-unit `a : Kˣ` is only a nonzero field element, not automatically an
algebraic integer unit, an S-unit, or a member of the existing short ideal/unit
families. No square-class generation, ordinary matrix-row relation, class number,
GRH, surjectivity, or rank theorem is introduced here.

## Verification and rejected attempts

The lead's final direct `-j1` whole-file compilation returned RC0 in
14471.0986 ms, source SHA256
`49EB8843BBD74D3FD87DF06A7D1F38F9235E382BDEBAA5F3117F33723A30CEFF`.
All three exported theorems pass `assert_axioms_only`, with only
`propext`, `Classical.choice`, and `Quot.sound`. The receipt is
`lead-final.stdout.log` in this directory.

The earlier failed reconstructions are not accepted evidence. They successively
exposed an underdetermined generic ring at the exponent hypothesis, a negative
ideal-exponent sign, an incorrect extra number-field instance, and the
`Multiplicative` wrapping of the factorization codomain. The natural-number
scalar conversion theorem is the root-level `ofAdd_nsmul`, not
`Multiplicative.ofAdd_nsmul`. The final direct replay checks the corrected source,
not these earlier drafts or the diagnostic `FactorizationProbe.lean`.

The named-module verification command is

```
lake build K28QuadraticIdealCorrection:leanArts
```

Its stdout and stderr are kept locally in `registered.stdout.log`. No replay
`.txt`, OLean, large dependency transcript, obsolete probe, or unverified data
file is included in the proposed Git component. A replay `.txt` would require
separate explicit justification and user confirmation before being committed.

The named registration build was independently collected with RC0 in
67864.412 ms and the same source SHA256 as the direct replay. It completed
successfully with all three standard-three-only axiom assertions. The
dependency-graph job count in that transcript is not a count of new
mathematical assumptions or fresh heavy computations.
