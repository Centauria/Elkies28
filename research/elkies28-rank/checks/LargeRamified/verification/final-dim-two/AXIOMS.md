# Final K28 signature and axiom report

This is a source-audit summary, not a compiler log.  The authoritative audit is
`src/K28FinalAudit.lean`, which can be checked with
`replay-final-audit.ps1`.  The declarations below use the project's actual
localized class group and actual K28 span.

## Functionals

```lean
def Elkies28.K28Final.chi110_actualFunctional :
  Elkies28.LargeRamifiedDimTwo.ModTwoClassGroup →ₗ[ZMod 2] ZMod 2 :=
  Elkies28.K28ActualFunctionals.chi110Functional
    Elkies28.K28NormCert.chi110_even_off_small Elkies28.K28Final.chi110_hsq

def Elkies28.K28Final.chi101_actualFunctional :
  Elkies28.LargeRamifiedDimTwo.ModTwoClassGroup →ₗ[ZMod 2] ZMod 2 :=
  Elkies28.K28ActualFunctionals.chi101Functional
    Elkies28.K28NormCert.chi101_even_off_small Elkies28.K28Final.chi101_hsq
```

## Actual evaluations

```lean
theorem Elkies28.K28Final.chi110_actual_eval : ∀ (i : Fin 3),
  Elkies28.K28Final.chi110_actualFunctional
    (Elkies28.LargeRamifiedFactorCover.largeRamifiedClass i) = ![1, 0, 1] i

theorem Elkies28.K28Final.chi101_actual_eval : ∀ (i : Fin 3),
  Elkies28.K28Final.chi101_actualFunctional
    (Elkies28.LargeRamifiedFactorCover.largeRamifiedClass i) = ![1, 1, 0] i
```

These are the requested independent patterns, in the order `(big, P1, P2)`,
up to the equivalent permutation `110`/`101`.

## Strict dimension equality and existing upper bound

```lean
theorem Elkies28.K28Final.dimW_eq_two :
  Module.finrank (ZMod 2)
    ↥Elkies28.LargeRamifiedFactorCover.largeRamifiedW = 2

theorem Elkies28.LargeRamifiedUpperBound.finrank_largeRamifiedW_le_two :
  Module.finrank (ZMod 2)
    ↥Elkies28.LargeRamifiedFactorCover.largeRamifiedW ≤ 2
```

## Axioms

The audit reports exactly the following for both functionals, both evaluation
theorems, `dimW_eq_two`, the upper-bound theorem, and the generic localized
character bridge:

```text
[propext, Classical.choice, Quot.sound]
```

No `sorryAx`, `native_decide`, additional axiom, or new class-group generation
premise occurs in the final declarations.  The audit source itself only prints
signatures, definitions, and axiom dependencies; it adds no mathematical input.
