# Scoped unit square-cover theorem

**Status: generic bounded interface checked; NOT YET a concrete K28 unit-cover or square-cover instantiation.**

The new exported theorem is
`Elkies28.K28UnitSquareRank.card_le_twoRank_add_two_of_unit_cover`.
For any `n`, two ring units satisfying the explicit
`binaryUnitSquareCover (signedUnitFamily u)` assumption, and `n` square ideals
whose binary generators have the full signed non-square exile property, it
proves
`n ≤ ClassCount.twoRank OrdinaryClassGroup28 + 2`.
It needs the standard kernel-rank identity and makes no class-group generation
claim.  It neither changes nor assumes `hrows`, `hpi`, exact class number,
regulator, regulator index, or numerical global-index equalities.

## Parent replay

Native CPython 3.12 and the installed Lake/Lakefile toolchain were used from
the repository root, on the existing pinned environment:

```text
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/UnitCoverRank/replay.py independent-03
```

Replay command: `python -B .../replay.py NEW_OUTPUT_NAME`.
The correct imported module was completed by `lake build K28UnitSquareRank`,
UTC 2026-12-12T14:23:55.508169Z through 2026-12-12T14:24:01.505795Z (the latter
recorded by replay.py); process exit 0. Lake reported successful completion
of the 21975-job closure; this is a closure/cache receipt, not a fresh build of
every import. Earlier fresh compilation using
`lake env lean -j1 -o .scratch/k28-unit-generic-compiled-04/K28UnitSquareRank.olean proof/K28UnitSquareRank.lean`
also succeeded. Logs under `.scratch/` remain uncommitted.

The source's `#print sig`, raw `#print axioms`, and `assert_axioms_only` output
was observed. Dependencies are exactly `{propext, Classical.choice, Quot.sound}`.
Replay's declaration-anchored forbidden scan passed. Initial wrapper attempts
`c94235f65cd34d24` and `016fa46452f147b0` failed respectively due to an
incorrect parent-directory count and the default Windows GBK source decode;
they are not successful full-replay certificates and were superseded by the
UTF-8/root correction above. Their Lean check in the latter case had finished,
but is not counted as a complete script success.

## NOT YET

- No literal ring basis is proved full from this generic theorem.
- No exact unit index, regulator, or strict analytic class-number interval.
- No unconditional Lean numerical global-index import this component.
- No terminal `hrows/hpi` exactness connector from this component.
- Generic theorem only; red proof-flow nodes are deliberately unchanged.
