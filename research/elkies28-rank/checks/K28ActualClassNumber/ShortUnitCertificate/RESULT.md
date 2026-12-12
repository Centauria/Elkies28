# ShortUnitCertificate result — bounded component

**PARTIAL: two explicit weighted finite-place vanishing pairs are authenticated by external arithmetic; their archimedean logarithmic rank and full-unit index remain NOT YET proved.**

## Actual witness produced

The compact `short.hex` pair has 9954 surviving selected rows plus the first 96
unselected original row IDs. Numbering is checked, not positional inference.
Expanding the reverse signed inactivation tape produces 78455 nonzero rows
with 421-bit maximum weight. Every one of the 92638 signed `FullData.A` column
sums for both weights is zero.

For each row the raw residual is `a+b*iso`, with `iso=-(theta+k)/c1`. The GP
verification uses the actual maximal order (proven discriminant factorization
and `nfcertify(K)=[]`). For every row it verifies the literal algebraic norm,
enumerates every degree-over-residue prime in the proven factorization of its
numerator, denominator or index, constructs the complete fractional principal
ideal product, and checks both `sum(v_p*f) = v_p(N)` and the literal HNF on
all branches. The final weighted valuation vectors at all 78361 branches are
zero, after 1433477 nonzero literal terms.

The independent split-prime cross-check evaluates the corresponding two raw
signed products by modular exponentiation, without implementing a characteristic
zero field homomorphism. At the three checked finite residue coordinates of
`q=1000001137`, the products are respectively
`(775408276,744545540,351397134)` and
`(608845992,501028031,585142568)`. Each triple is nonzero with product 1 mod q,
and none of the six elements is the rational unit 1. This is corroboration,
not a substitute for the all-prime-branch proof.

## Root replay of the public sources

From `D:\Spaces\Lean\Elkies28`, command:

```powershell
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitCertificate/replay.py --gp $env:TEMP/k28-native-pari2-88c4bcad346a/gp64-readline-2-18-1.exe --output .scratch/k28-short-unit-certificate-public-05
```

Background job `pwsh-558c88921abd45cd`, completed exit 0. Transcript in the
private `.scratch/k28-short-unit-certificate-public-05.txt`. It reads the
committed `input-data.zip` itself; no undocumented external `--data` path is
required. Each stage also has a private numbered receipt with its command,
UTC interval and child peak RSS. First export starts UTC
`2026-12-12T16:48:30.984838+00:00`; the last independent checker finished UTC
`2026-12-12T16:50:43.856797+00:00`.

Exported and independently decoded current Lean signed matrices matched:
149155 rows, 92638 columns, 2848019 nonzero entries. The final matrix certificate
was recomputed, not copied from the compact candidate. Fresh child peaks were
11.87890625 MiB for the Lean exporter, 5.31640625 MiB for the decoder and
5.31640625 MiB for its comparison.

The complete PARI child start/exit are UTC
`2026-12-12T16:49:21.595897+00:00`–`2026-12-12T16:50:35.577697+00:00`,
exit 0 with empty stderr, direct-child peak `103.4921875 MiB`.
An earlier complete successful root replay is job `pwsh-a0e538d8d3114972`,
ending UTC `2026-12-12T16:40:34.509839+00:00`; its current-in-source run did not
yet include the final explicit-environment guard. Environment: native
CPython 3.12, standard library only, fixed installed Lean/Mathlib for the
exporter, native PARI 2.18.1. This replay accepts cached imported Lean objects;
it is not a cold whole-repository build. It does not run or accept BNF/BNFCERTIFY.
No `native_decide`, floating-point class-number test or `exists n` result is used.

The latest root also reran the source GP component independently against
`.scratch/k28-dual-kernel/support.gp`, with the same exact marker, exit 0,
UTC `2026-12-12T15:27:11.044262+00:00`–`2026-12-12T15:28:25.515577+00:00`,
peak `103.65234375 MiB`.

## Corrected producer/checker errors (not arithmetic success receipts)

Early development versions mistook the 96 extra-row selection for all 56517
external rows, parsed GP list literals incorrectly, shadowed an input path by
a residue variable, and omitted reductions after modular accumulation. The most
recent corrected replay ran after all these fixes. A different old pair of
78263-row unit weights is **not** byte- or mathematically-identified with this
78455-row pair. A six-element claim `v=[1,1,1,1,1,1]` was correctly rejected.

Ad-hoc 160/800/2400/6000-bit interval experiments did not isolate an archimedean
logarithmic determinant certificate. These are not accepted proofs. A root
review subsequently identified a private calibration error in them: the
scripts changed a copied global precision but their imported
`log_interval`/`atanh2` still read the defining module's `BITS=160,Q` globals.
The very small printed numbers were therefore mislabelled raw scales and are
not evidence of logarithmic rank collapse (nor of independence). Any later
success must set the globals in the defining module and independently check
the scale and residuals; no such success is recorded here.

## NOT YET

This is an algebraically explicit unit witness. It does not prove that the two
units generate a finite-index subgroup pending exact archimedean-rank checking
and scalar normalization, let alone that their index is 1. No fundamental unit
basis, exact regulator, ordinary class number, Lean numerical global index,
complete odd-primary theorem or kernel equation is obtained. There is no new
Lean public declaration in the corresponding unfinished abstract-unit
`K28ShortUnits.lean`; that file is not built or committed as claimed proof.
Docs proof-flow and red ledger are unchanged.
