# Coordinator verification record

`smx5td7ba/m6`, direction d6, was accepted as a conditional covariant
Selmer Fitting producer. It does not assert normalized `hfit`, `h₂`/`haw`,
full-ray identification, or a unit theorem.

## Independent replay

The coordinator verified all source hashes and the R44 byte-identical copies,
then ran

```sh
bash .scratch/dk-sw-smx5td7ba-m6-review/replay.sh
```

The replay exited **0 in 6 m 46 s**, including lock waiting. It rebuilt the
accepted `ClassicalAuxiliaryPoint` and `ClassicalAuxiliaryInput`, the new
`CovariantSelmerFitting` implementation, and `Inspect.lean`, under Lean 4.36.0,
with pinned Mathlib/DedekindZeta revisions and the shared lock. The orientation
source `New.LiteratureInputs.BrumerStarkTheta` is reused from the locked upstream
cache, explicitly disclosed rather than claimed as freshly rebuilt.

All eight new reports in `logs/CovariantSelmerFitting.log` and eight in
`logs/Inspect.log` contain only `propext`, `Classical.choice` and `Quot.sound`.
The new source has no `sorry`, `admit`, custom axiom, `opaque`, `unsafe` or
`native_decide`. The complete signature inspection confirms the exact Selmer and
coefficient modules, not a newly manufactured class module. The latter part's
terminal receipt is:

```text
M6_COVARIANT_FITTING_REPLAY_OK: eight new principal reports, expanded signatures, standard axioms only.
```

Logs and expanded declarations are retained in `logs/`; `sources.sha256` covers
all four implementation sources, the replay and report, plus the retained
orientation source.

## Mathematical review

For a coefficient map f, membership in Fitt_R(M) + ker f is moved into the
ordinary base-changed Fitting ideal. This is just fitt_baseChange plus the
kernel calculation: no cancellation, division, determinant extraction, or
flatness. The evaluator at D.generator has exactly cyclicity kernel
`(X^D.order - 1)`, making the quotient sup-ideal in R44 disappear honestly.

The second coefficient map uses the previously checked minus-group-ring
cyclotomic equivalence. Its inverse and the exact cyclicity kernel are retained.
The induced polynomial member is identified with an involuted DK class word,
and its actual Fitting membership is on the original `D.selmer` base change at
any prime, including 2. An analytic HasUnitSubStar hypothesis for the class-word
comparison and the actual cone/cusp/classical input remain visibly in the
expanded statement.

The separate dyadic orientation theorem matters: inverseClassTheta maps to
thetaSharp#, whereas the generalized-Ribet polynomial maps to thetaSharp.
This rules out naively feeding the new member into R40/R47 without a further
correction or normalization step; no input normalization and no full-ray
presentation are claimed by this checkpoint.
