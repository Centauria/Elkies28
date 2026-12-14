# Bounded quotient by two exact modular determinants

## Result and scope

This component adds a new, actually computed determinant residue at
`p=1000000009` to the independently checked first-prime receipt. It recovers
`Q = |det(B)|/d = 1048576 = 2^20` from the previously checked strict interval
`0 < Q < 2^21`. The prior exact-unit/dyadic index certificate supplies the
lower `2^20 | [V:R]` and the augmented row relation supplies `[V:R] | Q`,
so the external presentation index is `2^20`. This independently replaces the
optional enormous integer-determinant reconstruction, not those premises.

**The original task's numerical Lean kernel certificate remains NOT YET.** No
`k28_presented_card`, complete Lean odd-primary theorem, actual `classNumber`,
`hrows`, or `hpi` result is claimed here. CRT alone gives neither the strict
bound nor the binary divisibility. See [../RESULT.md](../RESULT.md), especially
points 4–6, and the genuine [K28TightBound/ExactProducts.jl](../K28TightBound/ExactProducts.jl).
The latter is in the sibling directory `checks/K28TightBound`, not nested here.

## Determinant receipts actually used

Both determinants use the same selected `15746 × 15746` residual core, with
`11987260` nonzero entries, the checked sign `det(B) = -det(C)`, two threads,
and **FLINT 3.6.0**. Each has an agree-and-compare between `nmod_mat_det` and a
full classical LUP with parity and diagonal-product computation.

| Modulus | det C mod p | det B mod p | det B / d mod p |
|---:|---:|---:|---:|
| 1000000007 | 280310566 | 719689441 | 998951431 |
| 1000000009 | 416034264 | 583965745 | 998951433 |

For the actual second receipt, the producer was `pwsh-3e0dba483e98460e`, while
it was still registered, UTC `2026-12-13T20:08:02Z–20:33:52Z`, wall
`1549.742113351822` seconds, return code **0**, two threads. It was an actual
fresh modular computation, not an input Q chosen from a script. The raw receipt
is `.scratch/k28-bounded-quotient-det-review/det-p1000000009.txt`, SHA-256
`19aa32139f607dc1bbdb5264a654d227a1fcf725603583ff33c13fb43eb2ee7d`; first
CPU fields `74.979000` and `1470.411000` seconds for the built-in and LUP
components respectively. The combined CRT signed quotient residue is
`-1048576` modulo `1000000016000000063`; both d-inverses exist. The exact
positive integer in the externally established interval is unique. The
source/result JSONs are intentionally private generated artifacts, not Git data.

The independent verifier in `bounded_crt.py` rejects field-order errors,
wrong dimensions/rank/nnz, wrong signs, unequal two-algorithm residues,
non-canonical integers, noninvertible denominator residue, nonprimitive
decimal certificates, and unlocked integer/bound premises. `--fresh-native`
uses the public `../ExactMinor/flint_mod_det.cpp` producer with explicit FLINT
headers/import library/runtime and fresh inputs; it never requires a private
EXE. Its compile/run receipt boundary is recorded separately by that mode.

## Lead independent validation (after the GUI interruption)

The successful current-source aggregate command was

```text
.venv\Scripts\python.exe -B research/elkies28-rank/checks/K28GlobalIndex/BoundedCRT/bounded_crt.py --receipt-first .scratch/k28-index-determinant/real-20261211t2103/exact-mod-det.receipt --receipt-second .scratch/k28-bounded-quotient-det-review/det-p1000000009.txt --primitive .scratch/k28-index-determinant/real-20261211t2103/primitive-bezout.txt --root . --verify-current-literal --strict-quotient-bound 2097152 --q-is-integer-from-external-quotient-theorem --private-output .scratch/lead-bounded-crt-source-check-20261214b
```

Return **0**, private result timestamp `2026-12-14T00:09:18.249391Z`, producing
`EXACT_RELATION=c*SELECTED_MATRIX=d*FullData.A[4]` and
`BOUNDED_CRT_Q=1048576 Q_DIVISIBLE_BY_2POW20=True`. Its all-column source
check re-runs the public LiteralAllColumns verifier against **current packed
Lean source**: 92638 selected row IDs, 92638 columns, 1429881 signed
incidences, 78261 nonzero c-coordinates, gcd 1, integral Bezout 1. Actual output
gives **10711** decimal digits/35579 bits. It runs the fixed Lean version check
but is not a
Lean determinant certificate.

The same root also ran a private independently written CRT aggregator with the
old huge core-label/preprimitive parser and current public modular parser. It
returned **0**, UTC `2026-12-13T21:04:10.803375Z–21:04:45.973543Z`, ratios
`[998951431,998951433]`, signed center `-1048576`, positive Q `1048576`. This
second script explicitly did not re-run the strict floating-error bound or
recalculate class number. Its unsuccessful earlier attempts were source/parser
interface fixes, not accepted mathematics. A separate portable `replay.sh`
accepts caller-chosen interpreter, private output and new receipt paths.

Input receipt SHA-256 values: p1
`1e33ed64259529305f2a6049d39270ada7ef3c40d871984b5ee9ca846c859e27`; p2 hash
above; primitive
`ecd6f8d14f82820e2311884c18c60ccb94e94620a05753ca36d3c193da45f3ab`.
The final `bounded_crt.py` SHA-256 is
`19bc784d29faaa2e8eb9e52a45503a9285d29f7c2b8b04417af2d4da63f43f76`.

Root fixes during actual replay were: `HERE.parent` rather than
`HERE.parents[1]` for two sibling public checker paths, remove a redundant
primitive re-read, fix shell argument spelling `theorem`, and unambiguous
usage text. First invalid-path run returned 1 before numeric acceptance. The
second command passed; that distinction, rather than Git compilation alone,
is the arithmetic receipt.

## Failed full-integer alternative, preserved separately

The much more expensive whole integer `fmpz_mat_det_modular_given_divisor`
route must not be described as completed. Its last raw process record
`NATIVE_RC=3` and `FLINT exception ... Unable to allocate memory (8)`; it had
no successful determinant receipt. The new bounded-CRT computation needs no
such full integer determinant, and no stopped/failed job is represented as a
certificate.

**NOT YET:** a feasible kernel-indexed determinant comparison and/or checked
integral transformation in Lean, the actual ordinary class number/equality of
presented and class-group cardinals, and the final only-`hrows/hpi` connector.
No proof-flow rank node is turned green by this external improvement.
