# Elkies28

Research on the exact Lean 4 target from `FormalConjectures.Wikipedia.EllipticCurveRank`:

```lean
theorem rank_elkies28 : finrank ℤ elkies28.Point = 28
```

**Status: unresolved.** No proof of the exact `rank = 28` target or its negation
has been produced. The lower bound has been independently checked both by Lean
and by an exact finite-field certificate. The known upper-bound proof
(Klagsbrun–Sherman–Weigandt, arXiv:1606.07178) depends on GRH, so it does not
settle this unconditional statement.

## Contents

- `research/elkies28-rank/problem.md`: exact target and success conditions.
- `research/elkies28-rank/proof.md`: initial `NOT YET` outcome, exact remaining gap,
  completed checks and skipped checks.
- `research/elkies28-rank/exploration-addendum.md`: new verified reductions, K3/geometric
  certificates, parity and odd-prime results, and the status of the finite $p$-adic test.
- `research/elkies28-rank/notes.md`: literature search, mathematical obstruction,
  existing-work screen and verification log.
- `research/elkies28-rank/checks/StatementAudit.lean`: focused curve and statement audit.
- `research/elkies28-rank/checks/GroupRankBridge.lean`: independently compiled generic
  `finrank` bridge supplied by an Ultramath member.
- `research/elkies28-rank/checks/finite_field_counts.py`: exact small-prime point counts
  by two implementations.
- `research/elkies28-rank/checks/LowerBoundLocal.lean`: full rigorous lower-bound
  certificate, with axiom checks appended.
- `research/elkies28-rank/checks/F2Independence.sage`: independent exact $\mathbb F_2$
  certificate for the 28 published points.
- `research/elkies28-rank/checks/F2Independence.txt`: output of that exact certificate.
- `research/elkies28-rank/ledger.md`: Siege claims ledger, still open.
- `research/elkies28-rank/formal/README.md`: index of seven checked standalone draft
  reductions, their remaining hypotheses and the still-open upper bound.
- `research/elkies28-rank/checks/verify_draft_collection.py`: reproducible Lean,
  cross-file integration and matrix audit; the result is recorded in
  `checks/FormalDraftCollection.log` and `checks/FormalDraftReview.md`.

## Local audit

The audit uses the installed Lean 4.33.1 and Mathlib environment:

```sh
lean research/elkies28-rank/checks/StatementAudit.lean
lean research/elkies28-rank/checks/LowerBoundLocal.lean
(cd research/elkies28-rank/checks && sage -q F2Independence.sage)
python3 research/elkies28-rank/checks/verify_draft_collection.py
```

The draft-collection audit exits after about 30 seconds unless all seven standalone
modules (245 named theorems/lemmas), their foundational axioms, cross-file interfaces
and finite matrix certificate pass. The failed height-pairing experiment is excluded.
This remains auxiliary verification, not a proof of the exact target.

The full lower-bound Lean check took about 41 seconds and 7.8 GB RAM here. The Sage
check writes `certificate.txt` in its working directory and takes about 2 seconds.
These are independent lower-bound checks, not the official Left-to-Solve checker and
not proofs of the exact target.
