# AB8/AB9: consumption of the accepted ordinary aggregate

## Status

- AB7 bridge `K28AB7AggregateRows`: 【Lean 已验证】
- Parameterized consumer `K28AB8AggregateConsumer`: 【Lean 已验证】
- Terminal consumer `K28AB9AggregateTerminal`: 【已写源码，尚未通过验证】
  (blocked only by the missing `NonScalar.GeneratedAggregates.R000000R133640.olean`
  and its generated closure)

`proof/K28AB8AggregateConsumer.lean` has no import of the generated aggregate.
It takes

```lean
(hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
```

as an explicit argument and derives all 149155 actual ordinary row relations by
combining the accepted non-scalar interval with the already proved scalar tail:

```lean
theorem ordinaryRows_all (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (i : Fin 149155) :
    ordinaryPi (FullData.A i) = 0
```

It then instantiates AB3--AB6 with `ordinaryRows_all hfull`.

`proof/K28AB9AggregateTerminal.lean` is the minimal terminal module.  It contains
the only import of

```lean
Elkies28.NonScalar.GeneratedAggregates.R000000R133640.ordinaryPiOn_0_133640 :
  Elkies28.NonScalar.OrdinaryPiOn 0 133640
```

and defines the 22 unconditional aliases.  It cannot elaborate until the real
aggregate olean and its closure exist; no `hrows` is asserted by hand, and no
axiom, `sorry`, or external oracle is used.

## Lean verification of the parameterized AB8 module

Fresh source elaboration:

```text
output: .scratch/k28-ab8-build-01
command: lean -j1 -s65536 -M14000 --root proof
  -o .../K28AB8AggregateConsumer.olean
  proof/K28AB8AggregateConsumer.lean
RETURN_CODE=0
PEAK_JOB_BYTES=22523904000
ELAPSED_SECONDS=204.117
```

The run used the existing AB7/AB3--AB6 replay caches, the private A
`OrdinaryPiOn` overlay (`.scratch/k28-ab7-deps-04`, built from the fresh A
`OrdinaryPiOn` source plus B's NonScalar top-level replay links), historical
literal/four-assembly caches, and the project base path.  It is a fresh
elaboration of the new AB8 source, not a cold build of its imported proof tree.

Independent audit:

```text
output: .scratch/k28-ab8-audit-01
file: research/.../AB8AggregateConsumer/Audit.lean
RETURN_CODE=0
PEAK_JOB_BYTES=22525534208
ELAPSED_SECONDS=27.215
```

The raw audit log contains `#print sig`, `#print axioms`, and `assert_axioms_only`
for all 22 declarations.  Every `#print axioms` line shows only
`[propext, Classical.choice, Quot.sound]`, and all 22 `assert_axioms_only` lines
report `axioms ok`.

## What becomes available once AB9 compiles

Unconditional in `hrows` (AB3/AB4):

- `fullDataModTwoRelations_eq_ker_ordinaryPiModTwo`:
  the real mod-two relation space is exactly
  `LinearMap.ker (ordinaryPiModTwo ordinaryPrime)`;
- `ordinary_modTwo_range_finrank_eq_twenty` and
  `ordinary_modTwo_kernel_finrank_eq_92618`;
- `modTwoQuotientEquivRange`;
- injectivity of the actual
  `K28AB4TwoPrimarySplit.twoPrimaryToOrdinary ordinaryRows_all` and of
  `K28AB2TwoPrimary.ordinaryTwoPrimaryMap ordinaryRows_all`;
- existence of an actual additive left inverse and the actual splittings
  `ordinaryTwoPrimarySplit` and `twoPrimarySplit`, with kernel of the actual
  `twoPrimaryRetraction ordinaryRows_all`.

With the single remaining hypothesis
`hgen : Function.Surjective (ordinaryPiModTwo ordinaryPrime)` (AB5):

- `ClassCount.twoRank OrdinaryClassGroup28 = 20`;
- `hiddenDim = 0`;
- surjectivity of the actual
  `K28AB2TwoPrimary.ordinaryTwoPrimaryMap ordinaryRows_all`;
- exponent two, cardinality `2^20`, and
  `AddEquiv` from the real two-primary component to `Fin 20 → ZMod 2`;
- `(NumberField.classNumber K28Cubic.K).factorization 2 = 20`,
  `2^20 ∣ classNumber`, and `¬ 2^21 ∣ classNumber`.

With the single remaining hypothesis
`hcard : Nat.card Presented = 2^20` (AB6):

- `fullMatrixRelations = LinearMap.ker ordinaryPi`;
- every element of the real integral kernel has an odd positive multiple in
  `fullMatrixRelations` (this latter theorem does not need `hcard`).

No statement here claims:

- `hgen` itself (ordinary mod-two generation);
- `Nat.card Presented = 2^20` (the integer global index);
- integral surjectivity `ordinaryPi`;
- the full ordinary class number;
- triviality of the odd-primary part or of the full presented quotient.

## Exact remaining integration condition for AB9

Obtain or build the real aggregate olean:

```text
NonScalar.GeneratedAggregates.R000000R133640.olean
```

together with the complete dependency closure
`NonScalar.GeneratedAggregates.*` and
`NonScalar.GeneratedShards.*` required by its source.  In this repository the
accepted theorem is already present as source:

```text
proof/NonScalar/GeneratedAggregates/R000000R133640.lean
```

with declaration:

```lean
Elkies28.NonScalar.GeneratedAggregates.R000000R133640.ordinaryPiOn_0_133640 :
  Elkies28.NonScalar.OrdinaryPiOn 0 133640
```

After that olean and its closure are available (or after Lake has built them),
elaborate `proof/K28AB9AggregateTerminal.lean` with the resource-limited runner
used for AB8.  Then inspect the raw `#print sig`, `#print axioms`, and
`assert_axioms_only` output already embedded at the bottom of the terminal
file; it must show only `[propext, Classical.choice, Quot.sound]` for every
declaration.  A separate independent audit should import
`K28AB9AggregateTerminal` and repeat the checks.

Do not treat AB9 as verified until that elaboration and audit have actually run
and their raw output has been inspected.

## Resource/cache notes

- The accepted aggregate source tree has 2,946 `GeneratedShards` sources and
  149 `GeneratedAggregates` sources; no aggregate olean was found in A, B, or
  line2 caches at the time of this writing.
- The bridge `K28AB7AggregateRows` and its local bridge replay are independent of
  the huge aggregate: only `NonScalar.OrdinaryPiOn` and the scalar tail are
  imported there.
- AB8 peak job memory was 22.52 GB; AB9 will additionally need the full
  aggregate dependency closure.
- The known build environment and runner are documented in
  `research/elkies28-rank/checks/K28ActualClassNumber/AB2TwoPrimary/RunLimited.py`;
  previous AB builds used a 24 GiB job memory cap and a 20% CPU hard cap.
