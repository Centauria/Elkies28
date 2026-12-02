# Coordinator verification record

`smx5td7ba/m1`, direction d3, was accepted as the abstract
presentation-cokernel, Ext and torsion-dual identification. It is not a CM
Selmer instance or a global covariant/full-dual Fitting result.

## Replay and archive check

The supplied DKSWLemma421Duality.tar.gz contained only relative paths. It was
extracted under the coordinator's review directory; no archive commands were
executed apart from the reviewed replay script. All eight Lean files match the
working sources, and `work/Lemma421Transpose.lean` also matches the accepted R45
source byte-for-byte.

The coordinator then ran the frozen replay

```sh
bash .scratch/dk-sw-smx5td7ba-m1-review/archived/replay.sh
```

It exited **0 in 23 seconds**, rebuilding the R45 implementation, its inspector,
all five new implementation/sequence modules and the new inspector under the
pinned Lean 4.36.0, Mathlib `fc4f59e5` and DedekindZeta `15f9d0d3` environment.
The compilation used `-R` for the pinned source root and the work directory, plus
the shared lock. No coordinator object directory was prepended to LEAN_PATH.

All 28 required axiom reports contain only `propext`, `Classical.choice` and
`Quot.sound`. The full compiler/signature output is in `build/replay.log`;
`build/Sources.sha256` verifies the complete current source set and replay. No
admitted sorry placeholder, custom axiom, native_decide, opaque or unsafe
declaration appears in the retained source.

## Mathematical audit

The actual presentation connecting map was checked against Ext's degree-zero Hom
equivalence. Its kernel is the range of k.dualMap exactly, and projectivity of B
makes the connecting map to Ext^1 surjective. This proves the literal transpose
cokernel is the derived Ext group, not an artificially redefined replacement.

For a torsion group, Hom into the rationals vanishes. Injectivity of Q and the
covariant connecting sequence give both directions of Ext^1(N,Z) with
CharacterModule(N), without requiring N finite or of bounded exponent. In
finitely generated cases, the quotient by torsion is free/projective, so the
contravariant connecting sequence identifies Ext(N,Z) with Ext(N_tors,Z).

The full dual sequence composes the real presentation/Ext equivalence with the
additive torsion subgroup identification; it has no replacement Selmer or
annihilation assumption. Its final theorem transports R45's exactness, left
injectivity and right surjectivity explicitly through that equivalence. Actual CM
module instantiation and the covariant/full-dual arithmetic production needed
for the final DKSW endpoint remain separate and unproved.
