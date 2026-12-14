# AB17: unified conditional class-number endpoint

## Mathematical statement

Let `hrows` be the actual relation hypothesis

```lean
∀ i : Fin 149155, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0
```

and let

```lean
hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21.
```

Under `hrows` and `hlt`, this module proves:

1. `NumberField.classNumber K28Cubic.K = 2 ^ 20`.
2. The actual mod-two presentation map is surjective:
   `Function.Surjective (ordinaryPiModTwo ordinaryPrime)`.
3. The actual ordinary presentation map is surjective:
   `Function.Surjective ordinaryPi`.
4. `OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2)`.
5. `Nat.card OrdinaryClassGroup28 = 2 ^ 20`.
6. `ClassCount.twoRank OrdinaryClassGroup28 = 20`.
7. `Elkies28.K28HiddenCharacterBasis.hiddenDim = 0`.
8. The actual presented two-primary map
   `K28AB2TwoPrimary.ordinaryTwoPrimaryMap hrows` is surjective.
9. The actual ordinary two-primary component has exponent two and cardinality
   `2^20`, and is isomorphic to `Fin 20 → ZMod 2`.

No `hgen`, integer generation, presentation cardinality, determinant
certificate, or class-number equality is assumed.  All conclusions follow from
AB14, AB15, and AB5; AB15 derives both mod-two generation and ordinary
surjectivity from `hrows + hlt`.

## Proof mechanism

AB14 first turns `hlt` into `classNumber = 2^20`.  AB15 uses the resulting
two-primary subgroup and its exact cardinality to prove surjectivity of the
actual presentation maps and the class-group equivalence, without assuming
`hgen` or `hpi`.  The remaining mod-two, two-primary, and hidden-character
conclusions are then obtained by applying AB5 to the derived mod-two
surjectivity.

## Verification

- Fresh source elaboration:
  `.scratch/k28-ab17-build-01/build.log`, return code 0,
  `PEAK_JOB_BYTES=15331217408`, `ELAPSED_SECONDS=488.755`.
- Independent audit:
  `.scratch/k28-ab17-audit-01/audit.log`, return code 0,
  `PEAK_JOB_BYTES=14706458624`, `ELAPSED_SECONDS=25.793`.
- The audit file imports the freshly generated `K28AB17UpperBoundEndpoint`
  olean and `K28Audit.AxiomCheck`.  Every one of the eleven declarations in
  the raw `#print axioms` output depends only on
  `[propext, Classical.choice, Quot.sound]`; every `assert_axioms_only`
  check succeeds.

## Cache boundary

The AB17 source was elaborated fresh.  Its imported AB3--AB16 modules and
supporting literal caches came from the existing private replay directories
and `.lake`; this was not a cold build.  The LEAN_PATH prefix used

```
.scratch/k28-ab17-build-01
.scratch/k28-ab15-build-04
.scratch/k28-ab14-build-01
.scratch/k28-ab13-build-01
.scratch/k28-ab12-build-04
.scratch/k28-ab11-build-03
.scratch/k28-ab10-build-02
.scratch/k28-ab6-build-02
.scratch/k28-ab5-build-03
.scratch/k28-ab4-build-08
.scratch/k28-ab3-build-05
.scratch/k28-ab2-public-replay-01/build
.scratch/k28-odd-primary-index/literal-fresh-20261211-021215-611/build
.scratch/k28-odd-primary-index/four-assembly-20261211-014326-441/split
```

followed by the `lake env` base path.

## What this does and does not settle

This is a conditional A7 endpoint.  It shows that the only remaining numerical
input for the exact ordinary class number, the class-group structure, and
ordinary presentation surjectivity is the single upper bound
`classNumber < 2^21` together with the still-unimported all-row relation
hypothesis `hrows`.  It does not prove `hlt`; in particular A5 remains
blocked on the missing non-scalar aggregate olean, and A6's integral
global-index certificate is still open.
