# Direction C: local unramified ordinary filtration after DKSW Lemma 3.12

## New checked result

`AuxiliaryLocalFiltration.lean` proves three new declarations in
`ERH.DKRibet`, over the pinned Lean 4.36 source and using the accepted Lemma
3.12 producer without modifying it.

1. **`exists_unramified_lowerTriangular_of_frobenius`** starts with any
   continuous rank-two representation over a commutative topological ring and
   a basis in which one arithmetic Frobenius has explicit lower-triangular
   form.  If the representation is trivial on inertia, the same basis is
   lower-triangular on the **whole actual decomposition group**.  Its two
   diagonal entries are extracted as continuous characters.  The first is
   trivial on inertia and reads the chosen upper-left value at Frobenius; the
   second reads the chosen lower-right value.

2. **`exists_unramified_lowerTriangular_of_minpoly`** applies the accepted
   quadratic GL2 theorem at one Frobenius and then the preceding propagation.
   The coefficient algebra is only commutative, not necessarily a field or
   reduced.  It produces the full lower filtration and two continuous
   characters.  At the selected root `u`, the first character is unramified
   and has Frobenius value `u`; the other has value `algebraMap E K c - u`.

3. **`exists_ordinary_unramified_of_minpoly`** puts the same result in the
   ordinary-filtration shape.  Swapping the two basis vectors produces a
   basis with `(1,0)=0` whose lower-right character `δ` is continuous, is
   trivial on inertia, and evaluates to `u` at **every** arithmetic Frobenius.
   This is the local ordinary input at an unramified auxiliary place, with
   real Galois/group-theoretic content rather than a renamed package.

The second theorem does not assume irreducibility, distinct roots, or
invertibility of the constant coefficient.  No inversion of `2` or global
irreducibility is used in this local step.

## Proof mechanism

`lowerTriangularUnits` packages the lower-triangular invertible matrices,
including inverses.  For an actual place `A` over `v`,
`hA.isLocalGalois_decompGroup` and `denseRange_frob_pow_mul_inertia` give the
dense set of products of nonnegative Frobenius powers and inertia.  The
lower-triangular property is closed and holds on this dense set.  Continuity
therefore extends it to every decomposition-group element.

The diagonal entries are multiplicative by the lower-triangular matrix
product formula.  Their values and inverses are matrix entries, hence
continuity follows from continuity of the representation.
`Units.toHomUnits` turns the two diagonal monoid homomorphisms into genuine
unit-valued characters.  Frobenius uniqueness modulo inertia supplies the
value at every arithmetic Frobenius in the third theorem.  Finally,
`Matrix.GeneralLinearGroup.swap` exchanges the basis coordinates and yields
ordinary orientation, with the new `(1,0)` and `(1,1)` entries read directly
by the library's swap lemmas.

## Scope boundary

This is a real next step in DKSW §3.3 (the unramified part of the local
Lemma 3.11 construction following Lemma 3.12).  It is **not** a complete
Hida--Wiles existence theorem for source representations, a global
`AuxiliaryHilbertPoint`, a cofinal cusp congruence, a `ConeArithmetic`
producer, fully marked Fitting membership, full-dual Strong Brumer--Stark,
or `DKSWDyadicUnits`.  The initial representation, its quadratic minimal
polynomial, unramifiedness, and a root in the receiving coefficient algebra
remain explicit hypotheses.  In particular this result does not pretend to
construct those representations from actual Hilbert modular cusp forms.
It also does not treat the ramified/Steinberg case.

## Verification

Run

```sh
./replay.sh
```

The script uses `leanprover/lean4:v4.36.0`, obtains `LEAN_PATH` from the
locked `.scratch/dk-sw-layer-36/source` Lake environment, checks the Mathlib
and DedekindZeta revisions, and compiles under the shared `compile.lock` with
`-R` separately for each file.  It first rebuilds the unchanged accepted
`DKSWLemma312.lean`, then rebuilds `AuxiliaryLocalFiltration.lean` against
that artifact.  The log contains four axiom reports, all limited to
`propext`, `Classical.choice`, and `Quot.sound`.  There is no `sorry`,
`admit`, new axiom, `native_decide`, `opaque`, or `unsafe` declaration.
`build/toolchain.log`, `build/revisions.txt`, `build/replay.log`, and
`sources.sha256` retain the replay evidence and source hashes.
