# Ramified and special-inertia ordinary filtration after DKSW Lemma 3.11

## Outcome

`RamifiedLocalFiltration.lean` proves three new declarations in `ERH.DKRibet`
on the fixed DKSW layer.  They extend R36 precisely at its stated scope
boundary: the representation is no longer required to be trivial on inertia.
This is a local Galois/module result, not a Hida--Wiles or local-Langlands
existence theorem.

### 1. `exists_ramified_lowerTriangular_of_frobenius`

Start with a continuous rank-two representation over a commutative topological
coefficient ring and one fixed basis.  Assume that:

* one arithmetic Frobenius has the explicit lower-triangular matrix
  `!![u, 0; w, z]` in that basis; and
* every inertia element is lower triangular in the same basis and has
  upper-left entry `1`.

The lower-left entry and lower-right entry on inertia are **not** assumed to be
`0` and `1`.  The theorem extends the lower filtration to the entire actual
decomposition group and extracts two continuous unit-valued diagonal
characters.  The upper-left character is trivial on inertia and reads `u` at
the chosen Frobenius; the lower-right character reads `z` there and is allowed
to be ramified.

### 2. `exists_ordinary_ramified_of_frobenius`

Swapping the basis vectors gives the ordinary orientation `(1,0)=0`.  Its
lower-right quotient character `δ` is continuous, is trivial on inertia, and
reads `u` at **every** arithmetic Frobenius, not merely the initially chosen
one.  The conclusion has the same local shape consumed by
`AuxiliaryHilbertPoint.ordinary`: a continuous unramified character, all
Frobenius readings, and the two exact matrix identities.  Here the place may
be ramified in the representation, including a place above `p`; no global
unramifiedness hypothesis remains.

### 3. `exists_steinberg_inertia_cocycle_of_frobenius`

Under the sharper special-inertia hypothesis that both diagonal entries are
`1` on inertia, the theorem retains the continuous lower-left matrix
coefficient `β` and proves

`β (g * h) = β g * η h + ξ g * β h`.

Thus `β` is the actual lower-triangular cocycle, not an invented character.
On products of two inertia elements this reduces to
`β (g * h) = β g + β h`, while `β` itself need not vanish.  This captures the
nontrivial unipotent-inertia content of the special/Steinberg branch excluded
by R36.

## Proof mechanism

The proof uses the same genuine local Galois fact as R36, but under the weaker
and genuinely different inertia hypothesis.  Products of nonnegative powers
of Frobenius and inertia are dense in the decomposition group.  Lower
triangularity is multiplicative and closed, so continuity extends it from
those products to every decomposition-group element.  The diagonal entries
are multiplicative by direct two-by-two matrix computation and continuous by
continuity of matrix coefficients and inversion in `GL₂`.

Unramifiedness of the upper-left character now comes solely from the
upper-left inertia identity, rather than from triviality of the whole
representation on inertia.  Frobenius uniqueness modulo inertia gives its
value at every other arithmetic Frobenius.  For the third theorem, expansion
of the `(1,0)` entry of a product of lower-triangular matrices proves the
cocycle law; the two diagonal inertia identities then cancel its coefficients.

## What remains input

The fixed basis with the stated Frobenius and inertia matrices is an explicit
hypothesis.  In DKSW §3.3, the ramified `l ∣ level(f)` branch obtains such a
local shape from Carayol/local Langlands via an unramified twist of Steinberg.
This component does **not** prove that deep automorphic theorem, construct a
Hilbert cusp form or `AuxiliaryHilbertPoint`, or supply cofinal cusp
congruences.  It proves the local decomposition-group propagation and exact
ordinary/cocycle output once that local basis is available.

No `ConeArithmetic`, covariant Fitting member, Selmer deletion, full-dual
Fitting member, Strong Brumer--Stark input, selected-prime unit, general
`DKSWDyadicUnits`, classical `F = ℚ, n = 1` theorem, ERH, or Elkies28/rank
result is claimed.

## Accepted dependencies

`deps/DKSWLemma312.lean` and `deps/AuxiliaryLocalFiltration.lean` are
byte-identical copies of accepted R29 and R36, frozen only for reproducible
imports; they are not new results.  The new module imports R36 so that the
closure of lower-triangular matrices and the original local interface are
used unchanged.  All other imports come from the locked
`.scratch/dk-sw-layer-36/source` environment.

## Replay and semantic checks

Run:

```sh
./replay.sh
```

The script checks Lean `4.36.0`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`.  It uses the shared
`.scratch/dk-sw-layer-36/compile.lock` with `flock`, supplies `-R` for every
source root, rebuilds the two frozen accepted dependencies, builds the new
module, and separately elaborates `Inspect.lean` with expanded theorem
signatures and repeated axiom checks.

`build/replay.log` contains ten axiom reports: four for the accepted
dependencies and two reports for each of the three new theorems.  Every report
is confined to `propext`, `Classical.choice`, and `Quot.sound`.  The replay
also rejects errors, `sorryAx`, `sorry`, `admit`, new `axiom`, `opaque`,
`unsafe`, and `native_decide` in the new sources.  `sources.sha256` freezes the
new sources, dependency copies, result, and replay script.
