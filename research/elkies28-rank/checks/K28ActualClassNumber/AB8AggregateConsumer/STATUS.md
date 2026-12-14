# AB8: terminal consumption of the accepted ordinary aggregate

## Status

【已写源码，尚未通过验证】

`proof/K28AB8AggregateConsumer.lean` is written and contains the minimal
terminal consumer for

```lean
Elkies28.NonScalar.GeneratedAggregates.R000000R133640.ordinaryPiOn_0_133640
```

It cannot be elaborated in the current workspace because no olean for
`NonScalar.GeneratedAggregates.R000000R133640` (or its aggregate dependency
closure) exists under `D:\Spaces\Lean`, and building the full non-scalar tree
cold is outside the current resource budget. No `hrows` is asserted by hand and
no axiom, `sorry`, or external oracle is used.

The payload calls have been typechecked with `hfull` left as an explicit
parameter in `.scratch/k28-ab8-test-01/ScratchConsumer.lean`
(`RETURN_CODE=0`, `PEAK_JOB_BYTES=22526046208`, `ELAPSED_SECONDS=16.660`).
This checks the AB3--AB6 interface and all terminal theorem statements, but it
does **not** check the terminal import or replace an independent kernel audit of
`K28AB8AggregateConsumer.lean`.

## What the terminal module proves once the aggregate olean exists

From the accepted `OrdinaryPiOn 0 133640` and the scalar tail, the file derives
all 149155 actual rows:

```lean
theorem ordinaryRows_all (i : Fin 149155) :
    ordinaryPi (FullData.A i) = 0
```

It then instantiates the previously proved conditional modules.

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

## Exact remaining integration condition

Obtain or build the real aggregate olean:

```text
NonScalar.GeneratedAggregates.R000000R133640.olean
```

together with the complete dependency closure
`NonScalar.GeneratedAggregates.*` and
`NonScalar.GeneratedShards.*` required by its source. In this repository the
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
elaborate the terminal module with the same resource-limited runner used for
AB7:

```text
lean -j1 -s65536 -M14000 --root proof
  -o .scratch/k28-ab8-build-01/K28AB8AggregateConsumer.olean
  proof/K28AB8AggregateConsumer.lean
```

with `LEAN_PATH` containing the new output directory first, then the AB7/AB6/
AB5/AB4/AB3/AB2 and historical dependency caches, the aggregate olean root, and
the project base path. Then inspect the raw `#print sig`, `#print axioms`, and
`assert_axioms_only` output already embedded at the bottom of
`proof/K28AB8AggregateConsumer.lean`; it must show only
`[propext, Classical.choice, Quot.sound]` for every declaration. A separate
independent audit should import `K28AB8AggregateConsumer` and repeat the checks.

Do not treat the current file as verified until that elaboration and audit have
actually run and their raw output has been inspected.

## Resource/cache notes

- The accepted aggregate source tree has 2,946 `GeneratedShards` sources and
  149 `GeneratedAggregates` sources; no aggregate olean was found in A, B, or
  line2 caches at the time of this writing.
- The bridge `K28AB7AggregateRows` and its local bridge replay are independent of
  the huge aggregate: only `NonScalar.OrdinaryPiOn` and the scalar tail are
  imported there.
- The known build environment and runner are documented in
  `research/elkies28-rank/checks/K28ActualClassNumber/AB2TwoPrimary/RunLimited.py`;
  previous AB builds used a 24 GiB job memory cap and a 20% CPU hard cap.
