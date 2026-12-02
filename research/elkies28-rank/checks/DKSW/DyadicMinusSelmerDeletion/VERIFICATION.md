# Coordinator verification record

`smx5q390f/m3`, direction d4, was accepted as a one-orbit Selmer Fitting
base-change component, not as a complete covariant-cone or full-dual input.

## Independent replay

Background job `jmx5qub9c`, exit status **0 after 11 m 25 s** including shared
lock waiting:

```sh
bash .scratch/dk-sw-smx5q390f-m3-review/replay.sh
```

The script rebuilt the accepted R39 module (unchanged SHA-256 `e85d344...a97`),
the new base-change module and its expanded `Inspect.lean`, all with the fixed
Lean 4.36/Mathlib/DedekindZeta pins and explicit source roots. It checked that
each output olean exists.

The receipt is

```text
M3_DYADIC_MINUS_SELMER_REPLAY_OK: 18 standard-axiom reports; clean Lean 4.36 rebuild.
```

There are 8 R39 reports, 5 in the new module and 5 repeated in its independent
signature inspection; all use only `propext`, `Classical.choice` and
`Quot.sound`. There is no `sorry`, `admit`, custom axiom, `opaque`, `unsafe`
or `native_decide` in the new source. The source and dependency hashes are in
`ReplaySources.sha256`; all compiler logs and the full explicit signatures are
under `build/`, and `Independent.replay.log` retains the job receipt.

## Proof mathematics checked

The replay uses the source's `New.Selmer.fitt_baseChange` on R39's actual
integral Selmer identity and applies `Ideal.map_mul` and `Ideal.map_span`.
It does not infer exactness of the tensored Selmer short exact sequence and
does not assert flatness, a minus-factor splitting, or a covariant injection.

For `x = algebraMap σ` and `y = algebraMap σ⁻¹`, the direct relations
`x - 1 = x (1-y)` and `1-y = y (x-1)` give the two principal-ideal inclusions,
with the covariant inverse-Frobenius convention correctly retained.
The member version applies `Ideal.mem_mul_span_singleton` to any given
base-changed large-Selmer member; unlike a mapped integral example, arbitrary
`θ : R'` is permitted. The selected dyadic conclusion instantiates this with
the literal `minusGroupRing ℤ_[2] G c` and its `minusScalarAlgebra`.

The integral small-module square presentation and finiteness premises remain
visible. It does not identify the physical Frobenius or covariant assembled
cone, treat the norm-weighted second Euler factor, or solve the global Fitting,
full-dual, `h₂`/`haw`, unit or DKSW endpoint.
