# Coordinator verification record

`smx5q390f/m8`, direction d3, was accepted as a new classical
cyclotomic Artin–Dirichlet comparison, with the exact complete-modulus
depletion. It is not a completed classical or general Brumer–Stark theorem.

## Independent replay

All ten source hashes were checked before the coordinator copied the new files
to an independent review directory and ran

```sh
bash .scratch/dk-sw-smx5q390f-m8-review/replay.sh
```

The replay exited **0 in 3 m 9 s**, including lock waiting. It rebuilt six
accepted R31/R34/R35 sources and the three new modules, then independently
elaborated `Inspect.lean`. Lean 4.36.0 and the pinned Mathlib/DedekindZeta
revisions were used, with per-module output olean checks and the shared
compilation lock.

The retained `Replay.log` ends with

```text
M8_REPLAY_OK: 47 standard-axiom reports, including 20 for the new cyclotomic Artin development.
```

The 20 include repeated reports from `Inspect`, which inspects 14 declarations.
All 47 are restricted to `propext`, `Classical.choice` and `Quot.sound`.
No `sorry`, `admit`, custom axiom, `opaque`, `unsafe` or `native_decide` occurs
in the new sources. `ReplaySources.sha256` covers all ten source files, and
`replay-build/` holds the compiler and signature output. `Toolchain.log`
records the actual compiler.

## Mathematical interface review

The chosen Galois character is formed by composing the unit character with the
actual mod-M cyclotomic character. The ordinary Dirichlet character uses
`qzToComplex` and extension by zero. Triviality is respected on both sides.

The local proof makes the primitive-vs-imprimitive correction explicit. At a
modulus place, the induced residue is a nonunit and the Dirichlet coefficient
is zero. Away from the modulus, inertia lies in the character kernel and the
chosen Frobenius evaluates to the unit `v.q`; hence the remaining primitive
Artin coefficients and ray/Dirichlet coefficients agree. The product over the
full set of modulus places therefore supplies exactly the correction required
by `eulerProd_erase`, not an extra primitive-level Euler factor.

The Dirichlet Euler product is recovered for x>1. The zero comparison uses
holomorphicity of the scaled entire Artin/Hecke function and the Dirichlet
L-function on the punctured plane, with an explicit sequence tending to 2.
Nontriviality excludes the principal Dirichlet pole; no complex analyticity
is invented for the real Euler-product helper.

The Bernoulli and Jacobi results are direct uses of the unconditional R35
formula, with the same sign and inverse-c normalization. Final smoothing
congruence and unit production remain separate and unproved; the same holds
for the general fully marked covariant Fitting and full-dual inputs.
