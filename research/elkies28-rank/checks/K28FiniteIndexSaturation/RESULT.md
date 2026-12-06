# Scoped result (G): literal F2 lifting and a doubled-basis exactness criterion

## Outcome

Fresh source `K28FiniteIndexSaturation.lean` and `replay.sh` produced a real
exit-0 build in `verification/fix2/` under Lean 4.36.0 commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with the prescribed 14-entry
`LEAN_PATH`, `-j1`, private `-o`, and external `flock 9`.

The final status is

```text
2026-12-06T17:38:56Z  2026-12-06T17:39:59Z  K28FiniteIndexSaturation  0
```

All six `#print axioms` reports use exactly `propext`, `Classical.choice`, and
`Quot.sound`; `verification/fix2/axioms.json` records them.  The log also has
all six expanded signatures.  There is no `sorry`, `admit`, `native_decide`,
`opaque`, `unsafe`, new axiom, `External.*`, or `implemented_by` in the fresh
source.  Earlier rejected compile runs are retained separately in
`verification/final/` and `verification/fix1/`; neither produced a completed
olean or receipt and neither is the reported build.

## Proved mathematics

Write `R` for the existing literal
`K28IntegralKernelObstruction.fullMatrixRelations`, and `L` for
`Fin 92638 → ℤ`.  The module proves the following, without assuming integral
surjectivity or a class number.

1. `two_nsmul_mem_of_pi_single` expands any `2 • x` as the finite sum of the
   integer multiples of the doubled coordinate basis vectors.  Thus checking
   those basis vectors in a submodule proves doubling into that submodule.
2. `exists_integral_relation_rawRowModTwoHom_eq` lifts every member of the
   existing `fullDataModTwoRelations` to an integral raw relation in `R`.
   The proof is by `Submodule.span_induction`: raw rows lift definitionally,
   zero and addition lift directly, and a `ZMod 2` scalar `a` lifts through
   `(a.val : ℤ)`.  The cast computation uses
   `Int.cast_smul_eq_zsmul`, `Int.cast_natCast`, and `ZMod.natCast_zmod_val`.
3. `exists_raw_relation_add_two_nsmul_of_mem_modTwoRelations` writes every
   integral vector whose reduction lies in that mod-two row span as `r + 2 • z`
   with `r ∈ R`.  After lifting, every residual coordinate has zero image in
   `ZMod 2`, hence is even.  Choosing one half of each coordinate proves the
   decomposition.
4. Consequently, if all actual raw rows are ordinary class relations and every
   integral kernel vector reduces into `fullDataModTwoRelations`, then the
   additional doubled-basis containments `2 • e_j ∈ R` imply the literal
   equality
   `R = LinearMap.ker K28OrdinaryPresentation.ordinaryPi`.

The main declaration is

```lean
Elkies28.K28FiniteIndexSaturation.actual_kernel_eq_of_modTwoRelations_of_doubled_basis
```

Two alternative forms accept either the explicit decomposition or doubling on
all vectors.  The forward inclusion is separately proved from the row premises;
the reverse inclusion is just `x = r + 2z`, with both terms known to lie in
`R`.  This avoids the true-class-number comparison theorem.  It is also exactly
where the `[2]/[4]` distinction matters: mod-two ranks alone do not prove the
required doubled-basis containment.

## What remains open and was not asserted

* No ordinary small-class generation or integral surjectivity is proved.
* No complete 149155-row ordinary relation producer is proved.  `hrows` remains
  a visible input to the criterion.
* The one-sided exact F2 kernel containment used by the main theorem is not
  furnished by the accepted rank lower bound alone.  The criterion constructs
  its lift only after that membership is supplied.
* The doubled-basis containment is not a numerical restatement or a proved K28
  fact.  A Smith/HNF or equivalent finite-index certificate would have to prove
  it.  Neither the true class number nor an unconditional integral presentation
  is obtained.
* Therefore this is a scoped exactness mechanism, not a solution of the full
  ordinary generation/presentation campaign.

## Failed computational exploration

`SUPPORTING_EXPERIMENTS.md` and its raw logs document the exact-integer sparse
elimination, sparse-pivot variant, Sage mod-5 rank attempt, and exploratory
PARI `bnfinit`.  The first was killed (status 137) after dense fill; the second
and Sage rank timed out; PARI overflowed its approximately 4 GB stack and did
not return a BNF/class group despite GP's final shell status 0.  None produced
an HNF, SNF, index, mod-5 rank, class number, or generation certificate, and
none is imported or used by the Lean result.

## Fresh/adopted separation and replay

Fresh: `K28FiniteIndexSaturation.lean`, `replay.sh`, and all material in
`verification/fix2/`.  Adopted: the independently accepted m8 compatible
semantic environment and its accepted dependency caches, listed and hashed in
`ADOPTED.sha256` and `../m8/DEPENDENCIES.sha256`.  The old colliding TauCeti
rank-bridge olean is not imported.  `SOURCE.sha256` covers only the two stable
fresh files, not evolving logs or verification streams.

Run from this directory:

```sh
REPLAY_OUT="$PWD/verification/replay-new" ./replay.sh
```

A new nonexisting output directory is required.  The replay checks source and
adopted hashes, the 14-entry pinned environment, forbidden proof constructs,
actual exit status, expanded signatures, and exactly six standard-only axiom
reports before producing `Receipt.sha256` and `finished.txt`.
