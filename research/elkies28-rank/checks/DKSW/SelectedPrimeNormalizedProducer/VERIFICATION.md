# Coordinator verification record

The final report `smx5n7aeg/m6` (direction d1) was accepted after independent
source review and replay. This preserves a **conditional selected-prime unit
producer**, not a completed DKSW or ERH theorem. The source `RESULT.md` is
retained unchanged and states its own assumptions and boundaries.

## Frozen independent replay

The coordinator checked the hashes of all nine submitted implementation/check
sources, copied them separately, and ran

```sh
bash .scratch/dk-sw-smx5n7aeg-m6-review/replay.sh
```

The command exited **0 in 1 minute** with the submission's receipt:

```text
M6_NORMALIZED_INTEGRAL_REPAIR_OK: new quotient-to-integral lift, same-representative h10/normalization, selected-prime unit; standard axioms only.
```

The replay uses Lean 4.36.0 (`611c117b`), Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`. It rejects inherited /opt Lean
paths. Repository/source/library revisions are in `work/source-head.log`,
`work/toolchain.log` and the two LEAN_PATH records.

It rebuilds `MinusGroupRingBasis`, `DyadicIntegralLift`,
`ActualLayerIntegralNormalization`, all three uncached R13 kernel dependencies,
the new `DyadicClassRepair`, `SelectedPrimeNormalizedProducer`, and
`InspectFinal`, each into an explicitly requested output olean. It checks that
every axiom report contains only `propext`, `Classical.choice` and
`Quot.sound`, and rejects `sorry`, `admit`, `axiom`, `opaque`, `unsafe` and
`native_decide`. The coordinator rechecked all nine source hashes after the
frozen replay; `work/Sources.sha256` records their independent-copy arrays and
those checks pass from this directory.

The replay script is unchanged except that ROOT is derived with `git -C ...
rev-parse --show-toplevel` after moving to the independent review directory.
All Lean sources and the original report are byte-identical to the submission.
The first three modules are also byte-identical to the previously replayed
`IntegralNormalization/m6deps/` files; the new selected-prime work is their
same-representative class correction and endpoint, not a duplicate lift claim.

## Statement and mathematical review

The expanded main signature in `work/InspectFinal.log` was read. In particular,
both `h₂` and `haw` quantify over the same `normalizedIntegralLift`, the same
selected-prime ideal and the same two-stage class quotient. The proof first
obtains an honest unquotiented correction `ε • x = z + (1+c) • a`. It then
extracts a smooth unit from the real principal ideal submodule, uses the proved
orbit-coordinate injectivity to transport the same `(1-c)` normalization to the
chosen class representative, and applies the accepted NormalizedBridge unit
producer. The four final conclusions are the original off-prime valuation,
complex-embedding norm, complex-character Euler reading and smoothing clauses.

The covariant normalized Fitting member (`hδ`), raw parity (`hθodd`), dyadic and
Away2 relations, complete splitting and analytic values remain inputs. Neither
those relations nor a full-dual Fitting member are produced by this theorem.
