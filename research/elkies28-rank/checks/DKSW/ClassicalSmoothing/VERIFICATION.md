# Coordinator verification record

`smx5td7ba/m2`, direction d2, was accepted as a genuine cyclotomic
one-prime Jacobi smoothing component, including the descended unit, local
conditions, exact order and analytic Euler factor. It is not the completed
classical Brumer–Stark endpoint.

## Independent replay

All 15 source/script hashes and the byte-identical Jacobi/R46 dependencies were
checked before independently running

```sh
bash .scratch/dk-sw-smx5td7ba-m2-review/replay.sh
```

The replay exited **0 in 7 m 58 s**, including lock contention, and rebuilt all
14 required modules without an accepted R46 object directory on LEAN_PATH.
Lean 4.36.0 and the pinned Mathlib/DedekindZeta revision checks were kept, with
-R on every source root and the shared lock used for each compilation.

The expected counts give 61 axiom reports, all restricted to `propext`,
`Classical.choice` and `Quot.sound`. The final receipt is:

```text
M2_REPLAY_OK: 14 modules; 61 standard-only axiom reports; five expanded signatures.
```

The new modules contain no `sorry`, `admit`, custom axiom, `opaque`, `unsafe` or
`native_decide`. The 14 individual logs are in `replay-logs/`; the aggregate
receipt is `Replay.log`, the toolchain/revisions are retained, and source hashes
are `ReplaySources.sha256`.

## Mathematical review

The orbit quotient is the multiplicative product over every b modulo q, written
additively as a sum of Jx - J(x+b/q). The Jacobi family's multiplicative action
by the cyclotomic character replaces b by a unit multiple, so reindexing the full
sum proves invariance under the cyclotomic character's kernel and exact descent
to Q(mu_M). No distribution-root correction is needed or asserted. Units.mk0
packages the genuine nonzero subtype member.

The order comes from the actual Jacobi ordert formula and sum_floorDiff:
q*floorDiff(c,x) - floorDiff(c,q*x). Complex norm and off-p valuation one are
read from the family. principalUnits gives the true U-1<1 condition for a
smoothing prime q with q | p-1; IsPlaceOver transfers it to the actual finite
places, not an ambient dual inequality.

On residues, q-cycles multiply the index by a unit, yielding an inverse
character value rather than its forward value. The complete formula is
-2(q-chi(q)^-1)(c-chi(c)^-1)*depletedArtinL, with the Jacobi factor retained and
the exact possibly-imprimitive modulus. Coprimality and oddness remain visible.
It does not yet identify selected-prime/layerEulerReading, descend to an arbitrary
CM subextension, construct the final classical/general unit or provide global
Fitting/full-dual data.
