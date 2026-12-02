# Coordinator verification record

`smx5td7ba/m3`, direction d9, was accepted as a Jacobi-layer selected-order
component, with genuine constructed units and off-p/norm properties, not as a
full classical Brumer–Stark theorem.

## Replay

The coordinator checked that the two prerequisites are byte-identical to
accepted Jacobi files, verified all source hashes, and independently ran

```sh
bash .scratch/dk-sw-smx5td7ba-m3-review/replay.sh
```

The command exited **0 in 5 m 45 s**, including lock waiting. It rebuilt all
six implementation/inspection modules under Lean 4.36.0 and the pinned
Mathlib/DedekindZeta environment, with per-module output oleans and the shared
lock. The 23 axiom reports are confined to `propext`, `Classical.choice` and
`Quot.sound`; the source contains no `sorry`, `admit`, custom axiom, `opaque`,
`unsafe` or `native_decide`.

`logs/Replay.log` has the receipt:

```text
M3_REPLAY_OK: 23 standard-only axiom reports; actual general-E Jacobi-layer unit orders and degree-one modulus arithmetic.
```

`Sources.sha256` verifies the sources and replay. The full expanded local-place
signatures are retained, not just a numerical control computation.

## Mathematics and scope

Degree-one ramification and inertia imply that the decomposition group fixes
the actual layer field, and the valuation tower theorem then identifies its
order with the rationals. `ordRat_ofBase` connects the actual layer unit to
the chosen Jacobi family member, giving a translated floorDiff at a general
split point and exactly floorDiff at the base point.

All ell^b roots of unity belong to the literal layer since its fixing kernel
is defined by the cyclotomic character. The degree-one splitting lets a
Frobenius fix these roots, so the modulus congruence p=1 mod ell^b is proved
rather than assumed. `exists_isJacobiFamily` then genuinely builds the family
used in the unit producer. The level-eight nonzero order -1 is verified by
ordinary kernel arithmetic, not native_decide.

Off-p valuations retain their local C.valuation p = 1 formulation. The work
does not prove an arbitrary place splitting, an all-character/Euler-reading
identity, a smoothing congruence for the final classical unit, or any global
Fitting/full-dual/general DKSW statement.
