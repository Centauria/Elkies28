# Coordinator verification: norm/valuation descent

## Accepted scope and limitations

`smx6716l4/m2`, direction B, is accepted for a general relative-norm valuation
formula and its application to m6's constructed cyclotomic unit. It is not the
full classical Brumer–Stark/Stickelberger endpoint.

The frozen implementation and inspector were rebuilt from source under Lean
4.36.0 and the pinned Mathlib/DedekindZeta revisions, using the shared compile
lock. `bash replay.sh` exited **0 in 428,761 ms**. All **11** expanded
signatures and axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`; there is no proof hole, custom axiom, `native_decide`, compiler
error or `sorryAx`. The original fixed root calculation was preserved in the
independent review directory. In this adopted directory, the replay wrapper's
`ROOT` is now derived from `git`; this only makes the same driver portable to
the canonical path and does not change a Lean theorem or proof.

The endpoint and its objects were checked via the old m6 hashes and successful
receipt. Upstream cached objects are explicitly reused and not presented as
freshly rebuilt by this review.

## Mathematical audit

1. `locMap_eq_completionMap` uses dense algebraic image and continuity, so the
   alternative completed algebra structures are identified rather than assumed
   definitionally equal. `algebra_locMap_eq_completionMap` records the
   corresponding algebra equality.
2. The local formula combines the actual `New.v_localNorm` and
   `Ideal.absNorm_pow_inertiaDeg`. Semilocal norm factorization gives
   $$v(N_{L/K}x)=\prod_{w\mid v} w(x)^{f_{w/v}}.$$
   Taking logs gives the fibre sum with exactly the inertia weights needed by
   subsequent character/orbit sums. No split or unramified premise is added;
   normalized ramified valuations are part of the pinned local definitions.
3. Absolute values under arbitrary complex embeddings follow from the relative
   embedding-product formula, without inventing a restricted subgroup only
   because it happens to be easier.
4. m6's existing Jacobi unit is used with `Units.map (Algebra.norm k)` for
   every CM intermediate field `k`. On the same descended unit, the first unit
   embedding, weighted order and off-$p$ valuation statements all apply; `p` and
   the separate smoothing prime `q` are not conflated.
5. The surviving prefix is nonzero precisely when `c ≠ 1`, under the retained
   coprimality conditions, since the character values have complex norm one.
   This is a genuine nonvanishing statement, not a completed normalization.

## Remaining work

There is no complete character-weighted subfield roster/conductor/depletion
identity yet. The new valuation theorem must be composed with inflation and
Artin restrictions, rather than simply renaming old Euler factors. Further,
$N(u)-1$ does not equal $N(u-1)$; the after-norm smoothing congruence remains
separate work. The explicit prefix and its depletion factors have not been
absorbed into the integral Stickelberger/Brumer–Stark normalization.

The other new direction in `smx6716l4` ended without its promised general-F
Artin solution. That direction's exhaustion is not claimed here to have
completed general-F Artin/depletion or classical Brumer–Stark.

Receipts: `logs/CyclotomicNormDescent.log`, `logs/Inspect.log`, `Replay.log`,
`NewResults.sha256`, `Toolchain.log`, `SourceRevisions.log`, and
`DependencyObjects.sha256`.
