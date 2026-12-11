# FLINT replay driver

This is a **bounded native Windows source recipe**, not a completed replay or a
new global rank claim. Every current Python invocation uses
`python -B ...` (the recorded machine ran its CPython through `uv run
--no-project python -B ...`, but `uv` is not a dependency). DSH's bundled Python is not a supported
current launcher, and no WSL process/dispatch is part of the route. Portable
file mapping of a recorded absolute path is not a shell invocation. The removed
shell recipe and old process history below are archival only. All current lane
execution, including the reviewed POSIX route, uses `FlintOne.py`.
In particular, **do not continue old frozen WSL work and call it a fresh replay**.
New arithmetic requires a separate private native run and at most two workers.

Historical executions below retain their original run identities and failure
records. No new WSL/DSH-Python process or source edit is used to authenticate
those old receipts. They do not establish full 1381-record completion. It recreates the checked literal projection and independently evaluates
its 9954 × 9954 modular core using FLINT's recursive `nmod_mat_lu`. The projection
uses floating-point/BLAS; the independent determinant is FLINT integer/modular
arithmetic. Original determinant records and the full-row GMP denominator are
*comparison witnesses only*, not arithmetic inputs to a replay determinant.

No **bounded launch, lexical record count, small smoke test, or CRT reconstruction
of the selected minor alone** establishes a global order or rank-28 result.

## Files and control boundaries

- `FlintReplay.py` builds a **new private** `--run`, tests tiny BLAS/FLINT cases,
  optionally launches explicitly bounded native Windows workers, scans lexical
  receipt tags, or performs arithmetic verification. No WSL command is issued.
  Build refuses an existing run. Launch refuses existing receipts/work folders.
- `FlintLane.py` uses global **zero-based prime-index modulo eight** for
  `original_lane`, not the source lane-directory name. `--workers 1|2` selects
  the actual current work assignment (index modulo that count). One invocation
  handles only its explicit planned primes or a finite strata range. It refuses
  default-full execution through the public driver. Direct use must select
  `--p` **or** a positional finite global-prefix bound; both together and both
  omitted are rejected. The original/frozen WSL receipt lane identity remains
  mod eight, independently of the new native worker concurrency cap.
- `FlintOne.py RUN INDEX PRIME MATRIX ROW_IDS OPS` is the portable POSIX
  worker. It executes the pinned `RUN/flint-projector` and sibling
  `RUN/flint-lu`, hashes the code and raw inputs, exports the core/factor and
  calls exact FLINT. Optional `K28_*` variables control the recorded
  dimension, source/binary pins, data/BLAS roots, geometry and threads. The
  earlier `FlintOne.sh` is retired; old build pins remain historical only.
- `FlintProjector.cpp` exports the checked `literal_minor` routine after renaming
  the original determinant main. For a direct public source compile,
  `-DK28_EXPORT_ONLY=1` selects `ExactBlockedDet.cpp` relative to this source
  file. There is no unguarded fallback; either macro must select a generator.
  `--projector-source DIR` (`--generator-base DIR`) selects the actual source,
  authenticates its fixed SHA-256 and copies it into private `RUN`. A generated
  include wrapper then compiles those exact bytes. This driver creates no second
  public copy of the large generator. Missing/wrong source is a hard failure.
- `FlintLu.cpp`, copied into private `RUN/flint_lu.cpp`, is derived from the
  authenticated private implementation. This delivery **is not byte-identical**
  to old SHA `8353d6363562441acd6d6f5e6b9dbee044f8c67efc6ebc3d3e3d2071efd3c85c`:
  its text parser uses `nmod_set_si`, fixing negative-entry
  input. Public bridge `FlintLu.cpp` SHA-256 is
  `9c366351aaf301df573ec06f4dee452b26817a719d1322cc012bf1ac017c7379`.
  Its current bytes, scripts, wrappers and locally built executable pins
  are written to private `build-hashes.txt`.

The launch worker hashes every build-pinned file, raw input, campaign plan/witness
and local runtime DLL; it authenticates core size/hash, sign/factor file, full
rank/dimension fields and raw FLINT exit status. A new residue is compared to the
explicit original plan lane record **before** its local text receipt is committed.
Receipts are single-line tab-separated fields ending in UTC; no JSON proof result,
large core, binary, log, PID file, or private build output belongs in this source
checkout.

## Recorded identities

| object | value |
|---|---|
| original `ExactBlockedDet.cpp` | `0b18e0cb9fd1f9b524a942491bd8c1ce3726a9a3c07f4ff06c03a20a3e11ebc9` |
| `FlintLu.cpp` | `9c366351aaf301df573ec06f4dee452b26817a719d1322cc012bf1ac017c7379` |
| raw signed matrix SHA-256 | `64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45` |
| selected rows SHA-256 | `455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f` |
| inactivation tape SHA-256 | `08ab4f5c76620ae1e81b98d8183589cb4fefc785e39dad15f55e63812d36e56d` |
| original index-bound SHA-256 | `5687a49118eb64c27b96dc851a438a18a1590e8ac537bae884fc79910c106ac3` |
| raw dimensions / selected rank | `149155 x 92638 / 92638` |
| literal core dimension and rank | `9954 / 9954` |
| complete plan | `1381` unique 20-bit odd primes, descending order |
| literal core encoding | 24-byte header + centered signed `int32` |
| literal core byte count | `396328488 = 24 + 4*9954^2` |

The recorded raw files are matrix
`/home/centauria/k28-bockstein/solve.BHSrpdLi/source.sparse`; rows
`/home/centauria/k28-index-compute/v2minor.ids`; and tape
`/home/centauria/k28-index-compute/v2minor-inact.ops`.
`/home/centauria/k28-index-compute` supplies the historical POSIX FLINT/BLAS
defaults. Those **do not identify a native Windows FLINT installation**. This source
driver does not invoke WSL. Select explicit
absolute `--matrix`, `--rows`, `--ops` (or an actual similarly named
`--input-dir`), native dependency roots, and `--run` for a separately reviewed
environment. Prefixes merely map recorded POSIX paths to caller-selected local
or UNC roots; they never rewrite the campaign.

The intended available comparison campaign is
`/home/centauria/k28-index-compute/quotient-candidate-20261210c`; `--campaign`
must select it explicitly. The older `campaign-v2-row4-v1` record layout is not
interchanged silently. No claim here infers that another worker is finished.

## Native Windows build (historical route, not a new full replay)

For a fresh native build, set the five campaign/raw-data locations and the three
installed dependency roots explicitly, then select a **new** private run. The
builder also accepts explicit native tool roots; no installed-library default
is inferred from the recorded data paths. The following template intentionally
fails at `Resolve-Path` until the caller supplies real local locations:

```powershell
$run = Join-Path $env:TEMP ('k28-native-' + [guid]::NewGuid())
$campaign = (Resolve-Path $env:K28_CAMPAIGN).Path
$matrix = (Resolve-Path $env:K28_MATRIX).Path
$rows = (Resolve-Path $env:K28_ROWS).Path
$ops = (Resolve-Path $env:K28_OPS).Path
$flint = (Resolve-Path $env:K28_FLINT_HOME).Path
$blas = (Resolve-Path $env:K28_BLAS_HOME).Path
$lp64 = (Resolve-Path $env:K28_LP64_BLAS_HOME).Path
python -B research/elkies28-rank/checks/K28CRT/FlintReplay.py --build `
  --run $run --campaign $campaign --matrix $matrix --rows $rows --ops $ops `
  --projector-source research/elkies28-rank/checks/K28CRT `
  --flint-home $flint --blas-home $blas --lp64-blas-home $lp64
```

The tested installation used a local temporary extraction under
`hecke-class-48e2f0d61f8e404fae80edde9ebbe92b/depot/artifacts`: FLINT artifact
`b8e9a72afe9a9de2436dc53f02a9c01baf897be6` and LP64 BLAS artifact
`10f0163a0878cdc18e29a2d56bda06c4d5a6c3ae`; ILP64 BLAS was Julia
`1.13.4+0.x64.w64.mingw32`. Those are recorded environment facts, not portable
dependency defaults. Current setup needs no WSL dispatch or DSH Python.

The tested builder selected installed `cl.exe` / SDK, used `llvm-readobj` to
inspect imports and `llvm-dlltool` to create an import library from exported
symbols. It did **not download** a toolchain or attempt a POSIX/WSL shell.
The two BLAS ABIs are intentionally separate:

- the projector uses the explicit ILP64 symbol `cblas_dgemm64_` from
  `libopenblas64_.dll`;
- FLINT imports LP64 `cblas_dgemm` from `libopenblas.dll`.

It is incorrect to rename the ILP64 DLL as FLINT's LP64 dependency. The builder
copies the selected LP64 DLL into `RUN` as `libopenblas.dll`, preserves the
ILP64 DLL's real filename in generated imports, copies other required direct
runtime DLLs to `RUN/lib`, and hashes every selected copied DLL in private
`runtime-libraries.txt`. It does not install system components. Complete installed
native dependency roots remain caller-selected, not self-proclaimed portable
library identities. No implicit dependency-root replacement occurs at launch.

The native build created private `cblas-smoke-base.cpp`: `2*1 + 1*3 = 5`.
Signed 3×3 FLINT text input `[[1,0,-2],[1,1,2],[1,2,-1]]` produced determinant
`4 mod 13`; an elementary permutation produced `12 mod 13`. Runtime guard checks
also test the negated permutation (`1 mod 13`) and CBLAS. These are small-local
binary/input smoke tests, not a 9954-size arithmetic receipt. A successful
fresh executable build ended with
`BUILD_COMPLETE ... native_windows_smoke=negative_and_permutation_pass no_determinants_launched=1`.

Optional explicit native roots are `--flint-home` (the appropriate LLVM FLINT
artifact), `--blas-home` (installed Julia/ILP64 OpenBLAS root), `--llvm-home`
(`llvm-dlltool`/`llvm-readobj` directory), `--msvc-home` (complete MSVC tools
root), and required `--lp64-blas-home`. If installed ranges are ambiguous, the
driver refuses to guess. POSIX dependency values are not silently substituted.

### Current Python source validation

The former `FlintOne.sh`, `crt_one.sh`, `ReplayNative.ps1`, `GlobalReplay.sh`
and `replay.sh` wrappers are retired. `FlintOne.py`, `crt_one.py`,
`ReplayNative.py` and `replay.py` use the Python standard library. In the
current full index route they remain bounded historical CRT utilities; none
is asserted to have completed all 1381 residues. Earlier shell-specific
identity lines below are historical build pins, not identities of these new
Python sources. The current source syntax, parser rejection and CRT arithmetic
selftest have been repeated directly with the installed native CPython,
without invoking `uv`, `bash`, `pwsh`, or WSL.

Using `uv 0.13.13` and its native CPython 3.14 (not DSH Python), the public
CLI help and Python syntax checks passed. Parser-only tests rejected worker
count/cap pairs `(3,3)`, `(2,3)` and `(-1,2)` before any build stub or launch.
A private mapping test confirmed that Windows `Path('/recorded/path')` cannot
silently become a drive-relative input: an omitted prefix is now rejected.
Only an explicit caller-selected file-share prefix can map a recorded POSIX
path; ordinary `--prefix` default is empty. Neither this mapping path nor any
source validation launched a shell, read old run logs, or performed a new
large determinant. Read-only source identities include
`FlintReplay.py=c3e50272afdd02d0c29d974a0335d001539133a02e635cd625ca1501381265ea`,
`FlintLane.py=a08e339d6e9a561409bbcf8af168783224705090ff57688e5f9c5ed3d8963fc5`, and
`FlintProjector.cpp=20f53e10b1d0b924303f4b1c5e124d3659ac734e54405659ae47c2bd3382b6d8`.
These source checks are **not** a new arithmetic receipt and do not replace the
failed full run. The earlier eight-worker recordings below are historical only.

### Two exercised native primes

A fresh private directory built by this public driver, replayed through the real
FlintLane/native executable chain, has finite full-size receipts for **two**
independent primes:

- index 0, p=1048573: det=591339, factor=1048572, rank=9954, FLINT recursive
  LU=17.2759s; core SHA a5782e02961b5a273cb769a614571008cae6e86311c3cf0688bfc7aaa5e8c412.
- index 1, p=1048571: det=496792, factor=1048570, rank=9954, FLINT recursive
  LU=17.821s; core SHA 3234e661a972f31116f67e6d6a0e1e8be9793deea3549826706bdd8c5b59f747.

Both original read-only records matched their configuration-informed `det_mod_p`.
Raw/witness identities and core dimensions were verified; the check over both
returned `FLINT_SELECTED_RESIDUES_OK count=2 no_crt_claim=1`. This means
precisely two finite independent replay receipts, not eight or all 1381, nor CRT.
A launch of unplanned p=1048567 was rejected. A dry run of the explicit pair
validates build/source/data/campaign pins without making any residues. An altered
duplicate-exit-row log and a withheld record were rejected in an isolated private
copy; the passing runs' logs were not modified. A third completely fresh build,
final-reservation foreground replay and verification succeeded at index 2,
`p=1048559, det=382825, factor=1048558, rank=9954, lu_seconds=17.728`.
An explicit finite full-plan launch (`--limit-primes 1381 --max-primes 1381
--workers 8 --max-workers 8`, followed by its current read-only verifier) was
subsequently authorized. It uses its own fresh `RUN`, never an old working bundle;
its first 118 independently generated residues passed `--verify-foreign
--run NATIVE_RUN --campaign CAMPAIGN --limit-primes 118 --max-primes 1381`
returning `FLINT_SELECTED_RESIDUES_OK count=118 no_crt_claim=1` (single-reader job
`pwsh-7bfc4dee0ed84e41`, no WSL). **The full 1381 are not claimed complete.**
At 2026-12-11 01:17+08, this new native attempt had stalled at 283/1381 receipt
files with all eight workers gone. Failure logs explicitly contain `EXPORT_ERROR
core write`, `FLINT_LU_ERROR: truncated core row`, FLINT `Unable to allocate
memory (8)`, and one Python `MemoryError`. These are failures, not missing future
proofs; no failed work was counted or accepted. The separate historical WSL run
must not be counted as part of this native run. The `--verify`
/`--verify-foreign` command requires all selected receipts and bound math, so it
must run after workers finish. Successful private cores are
cleaned after receipt, not exposed in this public source directory.

### Earlier retained-core diagnostic (not a full run)

An earlier fresh run of the public projector did export a native 9954 core at
`p = 1048573`: `raw_selected_dim=92638`, `residual_dim=9954`, `factor=1048572`,
with `396328488` bytes and SHA-256
`a5782e02961b5a273cb769a614571008cae6e86311c3cf0688bfc7aaa5e8c412`.
Direct FLINT exact recursive LUP of that retained exported core printed
`det=591339 rank=9954 outer_factor=1048572 algorithm=recursive threads=1 lu_seconds=17.2759`.
Its value matched the explicitly selected campaign's old `det_mod_p` record,
one single independent residue. This is **not CRT reconstruction or completion**;
there is no automatic assertion that every worker uses this particular earlier
diagnostic receipt.

## Finite launch and foreground diagnostic

Native Windows only, with explicitly supplied mapped raw paths:

```powershell
python -B research/elkies28-rank/checks/K28CRT/FlintReplay.py --launch `
  --run $run --campaign $campaign --workers 1 `
  --prime 1048573 --matrix $matrix --rows $rows --ops $ops
```

`--workers` defaults **zero**, must be 1..2, and the hard `--max-workers` cap
defaults to and may not exceed 2. This new-launch cap does not stop, mix, or hot-swap
that old frozen run. At 2026-12-10 17:20:44Z lead reported suspending six old
POSIX workers and 18 descendants, retaining two old workers. **That is archived
process history, not an active route or a fresh replay.** Current tooling does
not resume or inspect that run; no old-worker PID should be called a current
native PID. Any new arithmetic starts separately with at most two native
workers. Verifiers are single-reader native Python processes through `uv`.
An explicit `--prime` or `--limit-primes` is mandatory and `--max-primes`
defaults **one**. Any explicitly enlarged prime-prefix cap must be supplied
consciously. No command here automatically starts all 1381 primes. More than two
new native workers are rejected. A finite `--limit-primes N` selects a global prime-list prefix, then
partitions that prefix by global-index residue modulo the chosen worker count;
direct legacy lane behavior uses its own explicit range. Repeated `--prime`s
select distinct planned primes. Launch returns after private PID/log creation,
not when computation finishes, and is not a completion certificate. Each chosen
prime has an exclusive private `reservations/PPPPPPP.txt`; a successful worker
releases it only after committing its receipt. Failure leaves a visible unresolved
reservation to prevent accidental duplicate arithmetic; inspect/resolve it before
any retry. Status prints these counts but does not treat PIDs as proof of life.
If the child fails before core/export work, a foreground diagnostic releases its
marker; failure after either core log appears retains it for inspection.

For one foreground explicit prime, use `--native-one --prime 1048573` with the
same explicit data/campaign paths. Both entry points validate the private build
pins and small FLINT smoke cases first. Neither touches or resumes an existing
working campaign. One new full-size residue may require substantial IO, time,
hundreds of megabytes of core storage, and FLINT memory: bounded means a finite
selection, not a promise of small resource cost.

Reviewed POSIX execution is available only through direct
`FlintLane.py ... --posix` on an appropriate reviewed POSIX machine, not Windows
native launch. It invokes `FlintOne.py` with the same native projector and
independent FLINT binary; it does not require a shell or `/usr/bin/time`.
Receipt envelopes are unchanged. Earlier shell runs remain historical and
`Exit status: 0` is checked wherever that old receipt format contains it.
No old data or custom WSL command is generated here.

## Status and arithmetic read-only checks

```powershell
python -B research/elkies28-rank/checks/K28CRT/FlintReplay.py --status --run $run
# REPLAYED_RECORDS n/1381 rejected=k
# STATUS_ONLY no_arithmetic_guard=1 no_crt_proof=1
```

Status is lexical/framing only. Incomplete or non-scan-only records are rejected,
but even a complete-looking record count is not an arithmetic proof.

```powershell
python -B research/elkies28-rank/checks/K28CRT/FlintReplay.py --verify `
  --run $run --campaign $campaign --p 1048573 --matrix $matrix --rows $rows --ops $ops
```

Normal native use supplies three existing local `--matrix/--rows/--ops` paths;
prefer that form. A recorded POSIX path has **no** implicit Windows share or
WSL mapping: `--prefix` is opt-in and defaults to empty. If used, it must name
an explicitly reviewed direct file-share path for that particular input root;
it never invokes WSL. From a genuinely native POSIX filesystem, use `--prefix ''`.
Verification never generates a replacement input or determinant fixture. It checks
raw/bound/witness SHA-256, exact configuration identity, source pins, full raw
and core dimensions, sign, core IDs and size, exact stdout receipt/exit status,
and equal original/new independent determinant residues.

With one/more `--p` or `--limit-primes`, successful audit prints only
`FLINT_SELECTED_RESIDUES_OK count=N no_crt_claim=1`; missing or failed selections
are not manufactured. Ordinary `--verify` without selection requires all 1381
receipts. `--verify-foreign` permits read-only receipt comparison without a
public-build settings contract, but expressly does **not** claim its binaries
or initial raw setup were reproduced. It is useful to audit a separately
prepared run without starting it.

The positive full-row certificate denominator `d` divides the selected minor.
For each original determinant residue `r`, verification computes `r*d^-1 mod p`
and checks `d*q = r (mod p)`. Only with all 1381 residues can CRT reconstruct
unique integer `q` satisfying `|q| <= H/d`, for the reviewed bound `H`,
provided `product(p) > 2*(H/d)`. No people-led statement beyond this selected
minor quotient is represented as a global rank result.
