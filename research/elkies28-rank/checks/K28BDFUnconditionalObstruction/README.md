# K28 unconditional-BDF cutoff obstruction

**Result:** compiled, standard-axiom-only proof that BDF Corollary 5.2's exact
inequality is false for K28 at every `1 < T ≤ 2^34`, including `200440`.
This is a negative cutoff audit, **not** ordinary generation or exact integral
kernel.

See `RESULT.md` for the source theorem, formulas, proof and precise open scope.

## Candidate sources

- `src/K28BDFUnconditionalObstruction.lean`: exact grouped prime sum,
  archimedean/discriminant constants, elementary cutoff-wide bound and K28
  failure theorem.
- `src/Audit.lean`: literal `200440` specialization.
- `work/bdf_unconditional_audit.py`, `work/bdf_unconditional_200440.out`:
  independent 200-bit interval support; not used by Lean.
- `work/OnBach-p1-14.txt`: text extraction used to check pp. 10–12 of the
  retained PDF.

## Replay

From this member directory, choose a nonexisting replay directory:

```bash
REPLAY_OUT="$PWD/replay-review" bash replay.sh
```

The script uses `elan run leanprover/lean4:v4.36.0`, the exact 14-entry
`LEAN_PATH` from `.scratch/dk-sw-layer-36/source`, `-j1`, private `-o` outputs,
and descriptor 9 on the external `compile.lock`. It builds only the two new
modules. It checks `SOURCE.sha256` and `DEPENDENCY_OLEANS.sha256`, rejects
forbidden constructs and nonstandard axioms, and writes raw UTC/RC records,
expanded signatures, axiom lines and `Receipt.sha256` into `REPLAY_OUT`.

Adopted caches, explicitly not rebuilt here:

- `.scratch/k28-maximal-order-replay-v1/out` (K28 maximal order/discriminant);
- `.scratch/elkies28-smxbzai3k-m5-review/fresh/out` (independently reviewed
  `TotalRealK28`).

No 1,351-module raw replay, 67-module full build, global build, GP/PARI class
number, or HNF computation is invoked. `src/Probe.lean` and early logs under
`logs/` are diagnostic drafts, not candidate sources. Only a fresh replay's
zero status is verification evidence.
