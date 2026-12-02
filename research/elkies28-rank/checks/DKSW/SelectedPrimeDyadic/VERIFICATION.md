# Coordinator verification record

`smx5q390f/m5`, direction d2, was accepted after checking the actual module,
all four expanded principal signatures, and the full-ray / ideal-class interfaces.

## Independent replay

From a frozen source copy, the coordinator verified all new and accepted
dependency hashes and ran

```sh
bash .scratch/dk-sw-smx5q390f-m5-review/replay.sh
```

The run exited **0 in 3 m 5 s**, including lock waiting, under Lean 4.36.0 and
the pinned Mathlib/DedekindZeta revisions. `SelectedPrimeDyadic.lean` and
`Inspect.lean` compiled to fresh output oleans. The accepted R32, R40,
ray-transport and bridge source files were checked byte-for-byte against their
reviewed cached inputs rather than relying on the member's names or comments.

Eight source and four inspection axiom reports contain only `propext`,
`Classical.choice` and `Quot.sound`. The new files have no `sorry`, `admit`,
custom axiom, `opaque`, `unsafe` or `native_decide`. The terminal receipt is

```text
M5_SELECTED_PRIME_DYADIC_OK: literal normalized h₂ supplied; selected-prime unit requires only the one-real Fitting dyadic member plus haw and the retained data; 12 standard-axiom reports.
```

`Sources.sha256` covers the new sources and `DependencySources.sha256` covers
the accepted inputs. The detailed compiler and expanded signatures are directly
in `SelectedPrimeDyadic.log` and `Inspect.log`.

## Class and representative checks

The covariant premise is used through the actual `minus_tmul_eq_zero_of_mem_fitt`
and the accepted full-ray projection, not through bounded characters. The new
group-ring summation identifies the transported fractional-ideal action with the
native signed divisor twists. The existing ray-class correction is pulled back
under the checked ideal/divisor equivalence.

Three separate principal corrections—the representative discrepancy, the smooth
principal divisor and the star correction—are all bundled into the principal
submodule of group action. This preserves the full `1+c` correction and gives an
odd multiple of the selected class. The accepted exact Z2 kernel theorem then
produces the literal dyadic tensor relation on the two-stage minus quotient.

The normalized version uses the same `hδ` and `normalizedIntegralLift` in both
its Fitting input and conclusion. The expanded unit signature proves `h₂`
internally and still visibly contains `hfit` and `haw`, HasUnitSubStar,
complete splitting, oddness and the Dirichlet data. No full-dual or Away2
relation is manufactured. Fully marked input and its normalized covariant
Fitting source remain open, as do the final unit/general DKSW and classical
smoothing conclusions.
