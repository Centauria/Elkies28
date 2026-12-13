# ShortUnitCertificate result — bounded arithmetic input

> **Correction (2026-12-13):** this component completes the genuine global-unit,
> rank-two and subgroup-log-determinant part externally. The later bounded
> character additions exclude every prime at most 151 from the unknown index.
> They do **not** prove `I<=151` or `I=1`; `../FullUnitIndex/RESULT.md` explains
> the necessary index-direction correction. Thus saturation, the true regulator,
> exact ordinary class number, numerical global Lean presentation, concrete-unit
> Lean instantiation and hrows/hpi remain **NOT YET**.

## Actual witness produced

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

### Final root replay including exact logarithmic rank

The final independently reviewed driver was rerun as job
`pwsh-90d6614f6a1c4ea7`, exit 0, with private transcript
`.scratch/k28-short-unit-certificate-public-09.txt`. The exact command differs
from above only in the fresh output directory `...-public-09`. Export,
independent decoding and comparison use UTC
`2026-12-12T17:57:43.563854+00:00` to `2026-12-12T17:58:15.547724+00:00`;
the child peaks are respectively 11.94921875, 5.31640625 and 5.31640625 MiB.
The exact PARI finite-place check runs UTC
`2026-12-12T17:58:19.132813+00:00`–`2026-12-12T17:59:13.826485+00:00`,
exit 0, empty stderr and peak 103.5078125 MiB. The complete transcript ends
UTC `2026-12-12T17:59:51.906376+00:00` with the one controlled terminal marker
`SHORT_UNIT_CERTIFICATE_COMPLETE exact finite valuations=0 and rank=2; this is not a full unit or class-number certificate`.
It includes the corrected all-row residual checker, the split-prime negative
control, exact rank bounds, raw dyadic-output acceptance and reconstruction of
their enclosures. This is not a cold rebuild or an exact unit-index certificate.

An intermediate run threw `NameError` after a comment and the residual array
were accidentally merged on one source line; a later run correctly rejected
stdout-only label assertions against the raw dyadic data file. Both failures
are superseded by the complete public-09 source replay, not counted as success
receipts. There was no finished public-08 replay of this current driver.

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
the scale and residuals. These ad-hoc experiments were superseded by the
independently corrected and replayed 800-bit log stage below, not accepted as
evidence for either zero or nonzero rank.

## Exact rank result (after the newer public log stage)

`log_rank.py` and the replay now enclose the four first-coordinate logarithms
and their determinant with 800-bit exact integer dyadic intervals. Precision
is explicitly installed in the defining module's function globals, and its
analytic-series tail bound is strengthened and checked at that precision.

- `log00,log01,log10,log11` absolute enclosures are respectively
  `[1259888869197334917829643,1259888869197334917829644]*2^24`,
  `[2080146708782977214583526,2080146708782977214583527]*2^23`,
  `[1634159749292724557833594,1634159749292724557833595]*2^24`, and
  `[1584316344453743532322213,1584316344453743532322214]*2^24`.
- `subgroup_regulator` has absolute enclosure
  `[1528509226852813063771127,1528509226852813063771128]*2^129`.

The actual determinant is negative; its stated absolute enclosure is strictly
away from zero. The full raw interval table is produced as `05-dyadic.txt`.
A separate review reproduced these enclosures at 1600 and 3200 bits and found
the intervals overlap. This establishes that the authenticated field units
span a rank-two logarithmic subgroup, not that its index is one.

## Tested unit-index primes, exact second review

Three independent finite-field nonpower runs now cover each prime through 29.
The corresponding q/prime sets are `q=1000001137` with `[2,3]`,
`q=1003242241` with `[5,7,11,13,29]` and `q=1003806481` with `[17,19,23]`.
The public extension invokes the old exact finite-field engine with the new
pair's explicitly parameterized actual stream identity, not a rewritten copy
of that old source. Every projective class has a non-1 character at one of the
three split-prime embeddings. This handles torsion and yields
`gcd(I,6469693230)=1`; there is no implicit full saturation.

Root job `pwsh-4c06316e37938719` reran the compact seed, literal-row norm check,
full signed left-kernel check, split raw-residue check and exact PARI finite
place certificate, then exact quadratic/cubic/higher characters. It found all
`p+1` nonpower identities at every tested index prime. Independently,
`pwsh-9eaffcf9348d4e8c` reproduced the exact pair and all residue computations
from the compact seed (before the final public location cleanup). Its receipt
is `.scratch/k28-short-unit-residue-independent-review/receipt.txt`; the reviewed
implementation is now the path-parameterized `independent_residues.py`.

The final complete source entry was independently replayed as
`pwsh-3073db06121c4ef0`, exit 0. Its (individually checked) output directory is
`.scratch/k28-short-unit-certificate-public-10`; the prefixed numbered receipts
include source export and exact GP finite-place evidence, exact dyadic rank
bounds, all three residue runs and their separately reconstructed streams.
The combined final independent checker root run
`pwsh-345aee3601ec4e9f` also exited 0 and confirmed each character and projective
set, before the final public source entry. It is a component of the public-10
replay as well. For the earlier development transcript the wrong path
`.../research/.scratch` and then the wrong `.../.scratch/pair.txt` lookups failed;
these were path fixes, not successful arithmetic receipts. No data were removed
or relabelled as successful in those runs. Exact root times are retained in the
number-stamped .scratch receipts, not a checked-in log file. Public-10's
individual start/end records are UTC `2026-12-12T18:25:00.238381+00:00`
through `2026-12-12T18:28:03.923095+00:00`; all child returns are 0. Actual
child peak working sets are 11.88671875, 5.3203125 and 5.31640625 MiB for
Lean export, source decode and comparison; 103.4765625 MiB for the complete
PARI ideal verification; and 5.30859375, 5.31640625 and 5.3203125 MiB for
the three residue producers. The subsequent independent compact-seed replay is
inside the root Python process, not separately measured as a child. The root
transcript records those children, version requirements, failures and the exact
terminal marker; it accepts cached imports from the pinned Lean installation,
not a cold full-repository build.

### Additional independent arithmetic rank certificate

The direct gcd of two of the actual 2×2 row-coordinate minors is 1. More
precisely, among the first three original compact coordinates, gcd of the
minors based on rows 0 and 1, and rows 0 and 2 respectively is 1. The complete
gcd computation was done in `.scratch/k28-left-lattice-primitivity/run01.txt`:
two nonzero minors suffice; the remaining minors can not change a gcd of 1.
This proves that the displayed two-vector lattice is saturated inside its own
rational row plane. It does **not** make it the complete left kernel: the
independently replayed nonzero selected determinant has `det=854188 mod 1000003`,
so the 149155-by-92638 matrix has rational rank 92638 and left nullity
**56517**, not two. Nonzero residuals between the pair and the other 56515
left-kernel directions would be additional required data, not a dimension fix.

## A finite target for saturation, not a finished saturation

Write `I>0` for this pair's algebraic-unit-lattice index, counted with torsion
`±1`, and let `I*R=RU`, the logarithmic determinant above. (The inverse pair
used for ideal valuations has the opposite log-signs and the same determinant
magnitude.) The existing [analytic result](../RESULT.md) has the rigorous upper
endpoint `HR=1451310256733214017128944280541801381885646426241437839513412206944838449832108561889/8796093022208`
for `h*R`. The actual two-torsion theorem supplies `2^20 | h`. Hence
`I <= floor(HR/(2^20*L)) = 151`, where
`L=1528509226852813063771127*2^129 < RU`. Independently evaluating these exact
integer/rational quantities gives also `h > 8037`, so with existing
divisibility `h >= 8040`, and `h < 158610870`; this is no isolation of `h`.

Root recomputation command on 2026-12-12, using the already independently
replayed exact inputs from this component and the existing analytic component:

```powershell
.venv/Scripts/python.exe .scratch/k28-class-certificate/NewUnitIndexBounds.py
.venv/Scripts/python.exe -c "from fractions import Fraction as F; L=1528509226852813063771127*2**129; U=1528509226852813063771128*2**129; HR=F(1451310256733214017128944280541801381885646426241437839513412206944838449832108561889,8796093022208); print(HR//(2**20*L)); print(HR//L+1)"
```

This ran in unoptimized CPython 3.12.14 and produced exactly `151` and
`158610870`. The previous class-certificate helper script was read first and
checked to contain no arithmetic caches, BNF calls or new field assumptions;
it independently recomputes `149155-92638=56517` and the positive bounds.
This is a new **numeric ratio** and a bounded prime-search target, not an
upper bound on the unit index. Since `R_U=I*R`, the analytic upper bound
actually constrains `(h/2^20)/I`, not `I` separately. Even after the later
exclusions through 151 were checked, `I=1` does **not** follow without a
separately established global index ceiling. These calculations are neither
a regulator evaluation, class-number certificate nor complete-generator proof.
The private BNF searches remain
unreturned and no value from them is used.

## NOT YET

This is an actual rank-two unit-plane witness. It does not identify its global
scalar normalizations or saturation index, let alone show that its index is 1.
No fundamental unit
basis, exact regulator, ordinary class number, Lean numerical global index,
complete odd-primary theorem or kernel equation is obtained. There is no new
Lean public declaration in the corresponding unfinished abstract-unit
`K28ShortUnits.lean`; that file is not built or committed as claimed proof.
Docs proof-flow and red ledger are unchanged.
