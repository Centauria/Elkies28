# K28ActualSupportCount — bounded, unconditional support interface

This component closes a **counting interface** for the actual 92638 selected
literal rows. It does not claim a numerical integer determinant, Smith normal
form, all-primary presentation, class number, `hrows`, `hpi`, or an integer
kernel identity.

- `actualA_row_support_card` computes that the exact retained nonzeros of each
  selected row have the card of the already audited `rowProject`. Its proof uses
  `rowCoverage_all_selected` and the committed `FullData.A`, not a new row source.
- `rowCountsCorrect` is a checked source-level counting premise, not an assumption
  hidden in a structure or a synonym for the desired conclusion.
- `compact_support_complete_of_rowCounts` supplies the actual support equality
  required by the earlier `K28CompactColumnIncidence.compact_column_relation`,
  from every local signed `blockOK`, these actual row counts, and equality of the
  two global incidence totals. An omitted, duplicate, or zero-coefficient entry
  changes the total or is invalid. This is global set completeness, not merely a
  count of checked samples.

The numerical primitive coefficient blocks and denominator have not yet been
materialized as successful full-kernel Lean proofs by this component.

## Single entry point

From a repository root with a fresh private output directory, run the same
interpreter selection entry on Windows PowerShell or POSIX bash:

```text
uv run --frozen --no-sync python -B research/elkies28-rank/checks/K28ActualSupportCount/replay.py --root REPOSITORY_ROOT --lake lake --out NEW_PRIVATE_OUTPUT
```

For bash only, the equivalent wrapper over the identical Python3 entry is

```text
bash research/elkies28-rank/checks/K28ActualSupportCount/replay.sh REPOSITORY_ROOT NEW_PRIVATE_OUTPUT
```

The driver records the exact subprocesses, UTC endpoints, RC, peak direct-child
RSS where exposed, stdout, and stderr. It uses `LEAN_MEMORY_LIMIT=6144` MiB and
`LEAN_NUM_THREADS=1` and invokes Lean with `-j1`; it does not use `native_decide`,
change dependencies, or aggregate unrelated test jobs. The output directory
must not exist. No `.scratch` file, build product, manifest, or log is committed.

`SmallTests.lean` independently evaluates the first literal selected row's
**projected** entry count as 21 with `decide +kernel`, not `native_decide`.
This is a projection-count semantic check, not the ordinary retained support
card of that row and certainly not an all-column numerical theorem.
