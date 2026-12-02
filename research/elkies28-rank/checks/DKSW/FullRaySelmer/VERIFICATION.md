# Coordinator verification record

`smx5td7ba/m8`, direction d7, was accepted as a genuine alternative
Selmer-to-full-dual Fitting route. It replaces the square-presentation premise
with real class-projection arithmetic, not with a placeholder.

## Frozen replay

The source hashes were checked before copying to an independent directory and
running

```sh
bash .scratch/dk-sw-smx5td7ba-m8-review/replay.sh
```

The replay exited **0 in 1 m 16 s**. It rebuilt the six AwayTwo sources, accepted
R48's FullDualFitting comparison module, FullRaySelmer, and Inspect under the
fixed Lean 4.36.0/Mathlib/DedekindZeta toolchain, with `-R` on each source root
and the shared lock. No previously retained output olean was used.

All fourteen inspected axiom reports contain exactly `propext`,
`Classical.choice` and `Quot.sound`. The terminal receipt is

```text
M8_FULL_RAY_SELMER_REPLAY_OK: 14 principal reports, standard axioms only.
```

Full source signatures are in `replay-build/logs/Inspect.log`; `replay.log`
has the timing and receipt, `sources.sha256` binds the adoption/replay inputs,
and `UpstreamInputs.sha256` additionally binds the important class projection
and layer generator source files inspected by the coordinator.

## Mathematical audit

The ray-class modulus is a positive value obtained from the arithmetic
`exists_exponent` theorem. It kills the finite quotient and so gives a genuine
isomorphism from finite ZMod characters to the full Q/Z character group,
without a bounded-depth hypothesis. Every part of precomposition and group-ring
inversion is checked when the projection is formed, so the resulting map is
the actual Z[G]-linear Selmer-to-ray-dual map.

For each full-dual character f, the library identity `exists_classProj_eq`
constructs a preimage of f − cf in Sel. In the minus quotient this is 2f. The
resulting map is onto after localization Away 2 because 2 is genuinely a unit
there; it is not a proof that finite class groups have arbitrary 2-division.
The coefficient comparison and the R-minus base change are therefore surjective
for every layer prime, including two. Fitting membership then transfers by the
real surjection lemma to the entire full-dual ideal.

The inverse-Stickelberger representative is preserved in that ideal and the
unchanged R23 consumer proves Away(2) annihilation on the original full ray
module. In addition, `selmerMinusEquiv` identifies norm image with the actual
plus range, and its generator theorem recovers the cyclic endomorphism used by
D.selmer. No new replacement class is postulated.

The remaining input is the actual normalized Selmer Fitting member. The module
is not identified with R32's one-real AssembledModule or with R40/R47's integral
lift; fully marked source data, selected-prime unit statements, and general
DKSW/ERH remain open.
