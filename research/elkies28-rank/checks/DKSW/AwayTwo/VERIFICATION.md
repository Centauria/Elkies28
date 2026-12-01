# Independent away-from-two replay

Accepted direction D of `smx4zbdnr/m3`, bounded component 11. `README.md`
states the mathematical scope and exact Fitting premise.

The coordinator rebuilt all six files in this package from copies identical
to the member sources. `DyadicIntegralKernel.lean` and
`AwayTwoIntegralKernel.lean` are also byte-identical to the canonical files in
`../`. All six commands completed under the pinned Lean 4.36 toolchain, and
all 26 axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`. Counts: 4, 2, 5, 6, 3, and 6 declaration reports respectively.
`Independent.replay.log` ends in:

```
M3_INDEPENDENT_REPLAY_OK: six modules; 26 standard-axiom declarations.
```

`replay.sh` is the member's full check with portable project-root discovery.
It compares the two unchanged kernels with `../`, verifies the original pins
and genuine source caches, and checks the counts and axioms itself.

The new dual transfer is not a proof of the remaining DK13/full-dual Fitting
input. In particular, the retained `DK13LayerStatement` is a proposition with
an explicit `[Fact (ℓ ≠ 2)]` stage assumption, not a proof of the required
dyadic condition. This accepted component establishes the resulting ordinary
`Away(2)` and two-power relations on the original, full divisor ray classes;
the annihilation/membership itself remains an explicit premise.
