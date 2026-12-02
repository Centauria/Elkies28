# Coordinator verification record

`smx5q390f/m7`, direction d5, was accepted as a bounded reduction from actual
standard ordinary Hilbert attachments to the target-free auxiliary package.
It is not a construction of Hida–Wiles source representations or a completed
fully marked Fitting input.

## Independent replay

The coordinator checked the frozen source hashes and ran

```sh
bash .scratch/dk-sw-smx5q390f-m7-review/replay.sh
```

The command exited **0 in 6 m 24 s**, including the shared-lock wait. It
rebuilt both modules and `Signature.lean` under Lean 4.36.0 with the pinned
Mathlib and DedekindZeta revisions and explicit `-R` for every source root.

All seven new declarations have axiom reports limited to `propext`,
`Classical.choice` and `Quot.sound`; there is no `sorry`, `admit`, custom
axiom, `opaque`, `unsafe` or `native_decide` in the new sources. The final
receipt is `M7_CLASSICAL_AUXILIARY_REPLAY_OK: two modules, expanded signatures,
seven standard-axiom reports.` Full compiler and signature logs are in
`build/`, and `sources.sha256` verifies the retained source bytes.

## Arithmetic and interface review

The Frobenius characteristic-polynomial derivation takes the trace clause from
`IsOrdinaryHilbertRepresentation`, the ray/diamond value from
`hilbertRayAvatar_at_frobenius`, and the residue cardinality from the actual
cyclotomic evaluation theorem. The level-cover proof provides the required
non-p/divisibility facts. No separate charpoly assumption is inserted.

`auxiliaryHilbertPoint_of_classical` then takes the actual ordinary local
representations at auxiliary points and builds the required good polynomial,
unramifiedness and ordinary filtration. The target coefficient function `a`
is supplied only at the target point; no target Galois representation is
postulated. Compact Hecke separation, ray-character determinant compatibility
and oddness remain in `ClassicalAuxiliaryPoint`.

The two cyclic-layer consumers retain their actual `ConeArithmetic`,
presentation and cofinal cusp hypotheses. They give the accepted determinant
ideal equality and the corresponding Selmer Fitting statement; they do not
identify it with the fully marked cone. `ConeArithmetic` construction, cusp
congruence, full Hida existence, full-dual input, `h₂`/`haw` and the general
DKSW unit remain open.
