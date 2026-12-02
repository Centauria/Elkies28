# Coordinator verification record

`smx5q390f/m1`, direction d9, was accepted as the transpose-cokernel homological
core of Lemma 4.21, not as an Ext/dual Fitting or general DKSW result.

## Replay

The coordinator checked the four submission hashes, copied the sources to an
independent review directory, and ran

```sh
bash .scratch/dk-sw-smx5q390f-m1-review/replay.sh
```

The replay exited **0 after 1 m 51 s**, including lock waiting, under the fixed
Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and
DedekindZeta `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` pins. It rebuilt
`Lemma421Transpose.lean` and the expanded `InspectLemma421.lean` under the shared
lock and explicit `-R` roots. The named linear maps, quotient definitions and
expanded principal signatures were inspected.

The ten reported axiom lists (eight source plus two inspection reports) contain
only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`,
`admit`, custom axiom, `opaque`, `unsafe` or `native_decide`. The replay's
terminal receipt is:

```text
M1_LEMMA421_TRANSPOSE_REPLAY_OK: exact transpose-cokernel sequence; 10 standard-axiom reports.
```

`build/replay.log` contains compiler diagnostics and expanded signatures, with two
explicit `Module.Free` instances visible. `build/Sources.sha256` verifies the
submitted source, inspector, replay and original report. No project source was
modified to accept the submission.

## Proof and scope review

Precomposition with a surjective `q` gives an injective map between the actual
transpose cokernels: a quotient relation is evaluated on selected preimages.
Middle exactness is proved directly: a dual functional vanishing on `U`
vanishes on `ker q`, descends through `q.quotKerEquivOfSurjective`, and therefore
belongs to the displayed cokernel image. Conversely the composite vanishes on
`U` by exactness at `V`.

The right-hand surjectivity uses a linear left inverse of `i`, obtained from
projectivity of the free quotient and the splitting theorem. This handles both
the free and zero-quotient cases without a side assumption. The completed proof
gives the exact quotient-cokernel sequence itself rather than appealing to an
Ext API. The separate `Ext^1(N,Z)`, torsion-dual and CM/Selmer identifications
remain absent. They must not be inferred from this component's acceptance.
