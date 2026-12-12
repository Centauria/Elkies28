# Replay result: UnitPlane

**Status: exact bounded component passed; the full unit basis and actual class number remain NOT YET proved.**

## Certified increment

For the two K28 weight rows, the final replay independently established:

- exact `W = E Y` identities for all 9954 compressed pairs and both extra seed pairs;
- `det(E) = d3`, `d4 = 3*d3`, `gcd(d3,30030)=1`, `d3.bit_length() = 35578`;
- gcd 1 of the primitive-plane minors (including the pivot-minor cross-check);
- 1425533 reversed exact signed additions, support 78263, and maximum coordinate bit lengths 17797 and 17802;
- two zero weighted columns over all 92638 columns of the fresh current
  `FullData.A` export, with all 149155 rows and 2848019 nonzeros compared;
- 149155 exact norm-polynomial identities and 156526 literal logarithmic
  terms, at 160 fractional bits with 64 series terms and a rigorous tail;
- strict logarithmic determinant magnitude bounds
  `1713972715686381119940704 * 2^35516` and
  `1713972715686381119940705 * 2^35516`, relative interval width below
  `2^(-134)`.

This determinant is `I*R`, where `R` is the true regulator and `I` is the
unknown positive index of the subgroup in the full unit lattice. Weakening
the existing external analytic interval and using the externally certified
`2^20 | h` yield an integer-index range whose logarithmic endpoints have
exponents **35379 and 35576**. This is emphatically not a completed
saturation or an exact regulator calculation.

## Root replay

Root independently ran, from `D:\Spaces\Lean\Elkies28`:

```text
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/UnitPlane/replay.py --data .scratch/k28-odd-primary-index/unit-full-input-20261211-102429-763 --output .scratch/k28-unit-plane-replay-20261212-072048
```

- Start: `2026-12-12T07:20:43.695394Z`.
- End: `2026-12-12T07:22:17.432550Z` (last child); wrapper exit code 0.
- Package command: `pwsh-6630b4cd84204ca8`, final status `completed, exit code 0`.
- Environment: direct CPython 3.12.14, standard library; installed pinned
  Lean/Lake only for the fresh signed-matrix export. No `uv`, Bash,
  arithmetic package, optimized Python, native-decision shortcut, or BNF
  result was used.
- Largest direct-child peak RSS: **781.59765625 MiB** in the independent
  plane checker. The producer used 111.34765625 MiB; exact log bounds used
  14.578125 MiB. These are process peaks, not total machine memory.
- All six numbered stages returned 0 and had empty stderr. The replay checked
  every required completion line, not merely process startup.
- Transcript: `.scratch/k28-unit-plane-replay-main-20261212-072048.txt`.
  Stage receipts and the large generated artifacts are in
  `.scratch/k28-unit-plane-replay-20261212-072048/`. They are private output,
  not committed source data.

The matrix export, independent decode, and byte comparison all ran anew. This
was not acceptance of an earlier producer report or a cached candidate.
Compilation of unrelated Lean declarations is outside this arithmetic replay;
no cold whole-project or complete-class-number claim is made.

## Still missing

This component must be combined with the reviewed `UnitSaturation` component
to interpret the two original relations as genuine ring units. No algebraic
proof that these units generate the whole rank-two unit lattice has been
obtained. The actual ordinary class number, a numerical Lean certificate of
the presented global index, full odd-primary Lean integration, and the final
integer-kernel connector with only `hrows/hpi` are **NOT YET** closed here.
No proof-flow ledger was updated as though a red node had been closed.
