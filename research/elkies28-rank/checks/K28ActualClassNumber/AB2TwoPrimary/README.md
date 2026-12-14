# K28 AB2: actual ordinary two-primary structure

This is a bounded component of the retained/hidden AB route, not an exact-class-
number or global-index certificate.

## Actual mathematical statement

`K28FiniteTwoPrimarySurjection` restricts an additive homomorphism to two-primary
components. For a surjection from a finite additive commutative group, the
restriction remains surjective. The proof uses the two-power/odd decomposition
of the source cardinality and integer Bézout coefficients; it does not assume a
classification theorem or an exponent for the target.

`K28AB2TwoPrimary` applies this to the real signed presentation. The hypotheses
are precisely the existing independent red-node inputs

```
hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0
hpi   : Function.Surjective K28OrdinaryPresentation.ordinaryPi
```

The all-row premise gives `fullMatrixRelations ≤ ker ordinaryPi`, hence an actual
surjection `Presented →+ OrdinaryClassGroup28`. Its two-primary restriction is
surjective. The existing mod-four certificate identifies the presented
two-primary component with `(Fin 20 → ZMod 2)`. AB1 supplies the complementary
lower bound through `C[2]` and `twoRank = 20`.

The public results are:

- `ordinaryTwoPrimaryMap_surjective hrows hpi`;
- `ordinary_twoPrimary_exp_two hrows hpi : ∀ x, 2 • x = 0`;
- `ordinary_twoPrimary_card hrows hpi : Nat.card C₂ = 2^20`;
- `ordinary_twoPrimary_equiv hrows hpi : C₂ ≃+ (Fin 20 → ZMod 2)`.

Here `C₂` is `AddCommGroup.primaryComponent OrdinaryClassGroup28 2`, with
`OrdinaryClassGroup28 = Additive (ClassGroup (𝓞 K28Cubic.K))`. This is a
conditional theorem about the real two-primary component, not merely a Selmer
rank bound or a statement about a surrogate class group.

## Replay and resource discipline

From the repository root, with native unoptimized Python 3.12:

```text
python -B research/elkies28-rank/checks/K28ActualClassNumber/AB2TwoPrimary/replay.py \
  --out .scratch/k28-ab2-two-primary-replay
```

The output directory must be new. The replay directly elaborates the generic,
AB1 and AB2 sources into that private directory, then imports the resulting
AB2 object in a separate raw-signature/axiom audit. It does not invoke a broad
parallel Lake dependency build.

Every Lean process tree is started suspended and assigned to a Windows Job
Object before execution. Limits are a shared memory hard cap (4 GiB generic,
24 GiB AB1/AB2/audit), a 20 percent whole-machine CPU hard cap and below-normal
priority. The environment also fixes `LEAN_NUM_THREADS=1`, and Lean receives
`-j1`. Logs are private and are never source inputs.

The cache boundary is explicit: the three named sources are freshly elaborated;
other imports use the fixed local dependency oleans, plus the previously
validated historical literal build

```
.scratch/k28-odd-primary-index/literal-fresh-20261211-021215-611/build
```

and its four-column shard cache

```
.scratch/k28-odd-primary-index/four-assembly-20261211-014326-441/split
```

This is not advertised as a cold rebuild of the full matrix certificate.

## Boundary / NOT YET

This component neither produces `hrows` or `hpi`, nor proves ordinary exactness.
It does not determine `Nat.card (V ⧸ R)`, the exact ordinary class number, the
odd-primary components, or a complete Smith presentation. Those parent-task
items remain NOT YET. In particular, the finite presented two-primary group is
not identified here with the whole presented group, and the real two-primary
result is not called `rank_elkies28`.
