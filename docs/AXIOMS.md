# Signature and axiom report

The authoritative audit is the Lean source itself: `proof/K28Audit/All.lean`
imports the six audit modules, prints the fully expanded signatures with
`#print sig`, prints the axiom dependencies with `#print axioms`, and calls
`assert_axioms_only` on every published declaration.  The build fails if any of
them depends on an axiom outside `{propext, Classical.choice, Quot.sound}`.

## The two functionals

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

They live on the genuine localized class group modulo two,
`Elkies28.LargeRamifiedDimTwo.ModTwoClassGroup`, and are built from the actual
Kummer units `chi110Unit`/`chi101Unit` of the normalized factor integers.

## Actual evaluations

```lean
theorem Elkies28.K28Final.chi110_actual_eval : ∀ (i : Fin 3),
  Elkies28.K28Final.chi110_actualFunctional
    (Elkies28.LargeRamifiedFactorCover.largeRamifiedClass i) = ![1, 0, 1] i

theorem Elkies28.K28Final.chi101_actual_eval : ∀ (i : Fin 3),
  Elkies28.K28Final.chi101_actualFunctional
    (Elkies28.LargeRamifiedFactorCover.largeRamifiedClass i) = ![1, 1, 0] i
```

These are the requested independent `101`/`110` patterns on the three large
ramified prime ideals, up to the equivalent permutation.

## Strict dimension equality and the existing upper bound

```lean
theorem Elkies28.K28Final.dimW_eq_two :
  Module.finrank (ZMod 2)
    ↥Elkies28.LargeRamifiedFactorCover.largeRamifiedW = 2

theorem Elkies28.LargeRamifiedUpperBound.finrank_largeRamifiedW_le_two :
  Module.finrank (ZMod 2)
    ↥Elkies28.LargeRamifiedFactorCover.largeRamifiedW ≤ 2
```

`K28Audit.Independence` re-derives the lower bound `2 ≤ finrank W` from the two
functionals alone (the 2×2 matrix of the two functionals on the classes `P1`,
`P2` is the identity, so the pair map is onto `F₂²`), and
`K28Audit.Independence.dimW_eq_two` combines it with the existing upper bound.

## Axioms

All published declarations depend on exactly

```text
[propext, Classical.choice, Quot.sound]
```

No `sorryAx`, `native_decide`, additional axiom, abstract replacement class
group, class-group generation hypothesis or `dim W = 2` input occurs.
