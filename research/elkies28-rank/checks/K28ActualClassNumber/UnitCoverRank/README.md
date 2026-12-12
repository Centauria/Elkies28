# Unit square-cover rank interface (bounded component)

This is a **generic algebraic interface**, not the exact class-number or global
index certificate. Given two explicit ring units with a checked Dirichlet
square cover, it derives at most two lost binary dimensions from
signed-independent square ideal classes. No concrete unit pair or nonsquare
family is instantiated here.

From the repository root, with pinned Lake/Lean available:

```text
python -B research/elkies28-rank/checks/K28ActualClassNumber/UnitCoverRank/replay.py NEW_OUTPUT_NAME
```

The output is created under a private `.scratch/k28-unit-cover-rank/` directory.
No JSON manifest, cache, or log is committed.
