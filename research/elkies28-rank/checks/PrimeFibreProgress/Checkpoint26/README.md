# Checked checkpoint: actual 26 prime-above places

## Scope

This is a checkpoint of a finite number-field result, **not** a solution of
`EllipticCurveRank.WeierstrassCurve.rank_elkies28` and not an official OMA
submission. It does not claim an unconditional rank upper bound, a localized
class-group bound, GRH, or a global Kummer-killing functional.

The public entrypoint is `formal/PrimeAbove26.lean`:

```lean
Elkies28.PrimeAbove26.ncard_primesAbove_eq_26 :
  (FactorPrimesAbove ElkiesDescent.e28Normal
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
    Elkies28.E28Norm.e28Factor).ncard = 26
```

The export concerns exactly the literal normalized-factor bad-prime set.
The sum has two fibres of cardinal 3 (at 3 and 5) and ten of cardinal 2,
hence 26. The individual ordinary K28 prime-ideal fibres are supplied by
`K28PrimeThree`, `K28PrimeFive`, `K28PrimeSeven`,
`K28PrimeElevenThirteen`, `IntermediateFibres`, `K28RepeatedRoots`, and
`K28PrimeTwo`. The common literal transport is summarized in
`BadPrimeFibreSum`; `PrimeAbove26` instantiates its eleven non-3 inputs with
the checked declarations.

## Dependencies and reproducibility

`source-files.txt` is the recursively collected local-Lean import closure,
54 files including the standalone entrypoint. The remaining dependencies are
established lower-bound/normalization and norm/factor infrastructure needed by
those declarations; identifying a dependency as reusable does not make its
optional class/rank conclusions part of this checkpoint's result.

Run from the repository root:

```sh
python3 research/elkies28-rank/checks/PrimeFibreProgress/Checkpoint26/rebuild.py
```

The script builds into `.scratch/26-place-build/out` only, without
`.scratch/descent-export` imports, and fails immediately if a source stage
fails. The actual captured `build.log` accompanies the source in the commit.
A direct entrypoint build against the established local dependency cache took
2.20 seconds and printed exactly the standard `propext`, `Classical.choice`,
and `Quot.sound` axioms (`entrypoint.log`). The serial clean rebuild completed all 54/54 stages; recorded Lean times total
275.682 seconds (`build.log`, `Verification.md`). Peak RSS was not separately
instrumented in that script and is not claimed here. The standalone entrypoint
prints the standard three axioms; see `Verification.md` for the log audit and
source hashes.

`Source.sha256` lists the source hashes. This is a package in the project's
connected `Centauria/Elkies28` repository; it is not a "proof accepted by the
original LeftToSolve checker" claim. Other modified/untracked project files
are deliberately outside this checkpoint commit.
