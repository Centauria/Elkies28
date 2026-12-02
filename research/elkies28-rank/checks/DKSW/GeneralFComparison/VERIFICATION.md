# Coordinator verification: general-F cyclotomic characters and depletion

## Accepted component and its boundary

`smx6e77ht/m5`, direction d4, is accepted for a genuine local/global character
and place dictionary, not for general Artin base change or a Brumer–Stark
unit. `layerCyclotomicQuotientCharacter` is a residue-projection character:
its pullback is exactly `restrictQZChar ℚ E⁺(cyclotomicQZChar ψ)` on the
actual layer group, with no surjectivity premise. It does not assert that every
character of every CM subextension has this form.

The main pullback uses the first coordinate of `layerPlusEmb`, cyclotomic
equivariance and the actual quotient definitions. Evaluating conjugation gives
the correct oddness condition. Norms at rational smoothing places acquire the
exact `inertiaDeg` powers `1−χ(q)^f q^f`; these are not flattened to χ(q)q.
The dyadic factors are kept on the literal set
`(finite_natCast_mem (K := E⁺) 2).toFinset`, identified with the full finite
fibre above the unique rational dyadic place. No single-prime global ramified
comparison is replaced by convenience. The ramified version deletes the product
only under the explicitly retained all-ramified inertia hypothesis.

The older complete orbit sum is rewritten with the literal quotient character,
retaining its old full-roster cyclotomic-surjectivity premise, outer factor
2, inverse χ(q), Jacobi constant and all rational depletion factors. The other
side still contains the rational Artin value. There is **no proved general-F
Artin induction equality or ramified local comparison**, and no arbitrary
character/even/trivial/full unit claim.

## Independent replay

The independent replay rebuilt `GeneralFComparison`, `LayerPullbackComparison`,
`LayerOrbitCharacterReading`, and `Inspect` under Lean 4.36.0 and pinned
Mathlib fc4f59e5 and DedekindZeta 15f9d0d3, with the shared compile lock.
It finished with

```text
M5_GENERAL_F_REPLAY_OK: 4 modules; 16 new standard-only axiom reports;
32 reports including the unchanged dependency; seven expanded signatures.
```

All reports use only `propext`, `Classical.choice` and `Quot.sound`; the source
has no `sorry`, `admit`, custom axiom, native_decide, opaque or unsafe.
The first replay attempt compiled all Lean modules but its final dependency
hash check had a source-layout-specific object path. Only that driver's ROOT
lookup was patched to derive the project root through Git and pass it to the
Python checker. Lean sources and substantive inputs were unchanged; the full
replay then exited zero. `logs/*.replay.log`, `logs/*.time`, `Replay.log`, and
`coordinator.stdout.log` retain the exact compiler and driver history. Retained
old objects are identified by hash rather than presented as a fresh recursive
rerun of every upstream theorem.
