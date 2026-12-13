# LiteralAllColumns — direct current-source arithmetic replay

This is a bounded exact Python verifier for the full primitive coefficient
relation. It **does not install an unverified numerical identity into Lean**;
it is separate from `K28ActualSupportCount`'s proven support-count theorem.

Verification starts again from the committed
`proof/K28SelectedRowLiteralData.lean`, `proof/FullData/Projection.lean`, and
`proof/FullData/Payload.lean`. Decimal `selectedRowPage` entries are decoded
as 18-bit source-row ids, packed matrix entries are decoded using the actual
keep map, and each `K28PRIMITIVE1` record's slot/source-row pair is compared to
the current selected rows. Each column's sparse coefficient times signed-entry
sum is compared to `d*A[4]`. All 92638 columns are included, with no sampled
0-column substitutions. The explicit Bezout payload is also recomputed.

The first number in each `coefficient` record is an actual sparse slot. It must
be strictly increasing and may skip a slot, so dense-enumeration checks against
`0,1,2,...` are intentionally rejected. The excluded row has weight `-d`;
the relation is therefore `cB=d*A[4]`, not `-d*A[4]` or signed `-cB`.

The file `primitive-bezout.txt` is an explicit external input, produced by the
recorded public primitive-row/dense-column portion of `K28GlobalIndex`. This
script does not rerun that expensive sparse-elimination production, and does not
treat the input name as a claim about present matrix labels. The source decoding
and per-column re-evaluation are the actual checks. There is no dependence on
flaky numeric packages, Python `uv` packages named for M4RI, floating point, or
unchecked source text parsing with ignored syntax.

## Single entry

```text
uv run --frozen --no-sync python -B research/elkies28-rank/checks/K28GlobalIndex/LiteralAllColumns/verify.py --root REPOSITORY_ROOT --primitive-bezout EXACT_K28PRIMITIVE1_INPUT --out FRESH_PRIVATE_OUTPUT
```

On bash, `replay.sh REPOSITORY_ROOT EXACT_K28PRIMITIVE1_INPUT FRESH_PRIVATE_OUTPUT`
uses the same Python3 entry and pinned repository environment. This material is
never built into a Lean module, never implies `hrows/hpi`, and never supplies
the genuine field class number. A failed receipt is still failed even if a
shell command subsequently exits zero while displaying its diagnostics.
