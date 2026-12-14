# ShortUnitIndex: bounded saturation replay

## Scope

This NEW public source directory turns the **private** audited character
producer and its independent replay into a reproducible public-chain check for
the two explicit short units. It does **not** introduce a fundamental-unit or
class-number proof.

**Only genuine short units accepted by the external finite-valuation checker,
together with the finite-field p-saturation calculation, are covered. They are
not fundamental units until the corresponding global-unit objects are proved.
No class number, true ordinary regulator, `hrows`, or kernel/generation
conclusion is made.** A successful return code is an exact arithmetic receipt,
not a new Lean theorem or an `I=1` claim.  The companion
`../FullUnitIndex/RESULT.md` records the correct regulator-index direction.
The characters exclude every prime through 151 from the unknown unit index,
but **there is no proved upper index ceiling 151**. Consequently these data
do not prove magnitude-I saturation, equality of the subgroup and global
regulator, a class-number corridor, or concrete-unit Lean instantiation.

## Exact source layout (no guessed parent indices)

With the original public placement,

```text
D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks\K28ActualClassNumber\ShortUnitIndex
```

`HERE` is this directory. Python `Path.parents` is zero based, so:

| Path | Zero-based expression |
|------|-----------------------|
| `K28ActualClassNumber` | `HERE.parents[0]` |
| `checks` | `HERE.parents[1]` |
| `elkies28-rank` | `HERE.parents[2]` |
| `research` | `HERE.parents[3]` |
| `Elkies28` | `HERE.parents[4]` |

Consequently the actual code uses

```python
ROOT = HERE.parents[4]
SHORT = HERE.parents[0] / "ShortUnitCertificate"
```

The initially guessed source expression `HERE.parents[3]` is `research`, not
the workspace, and `HERE.parents[1]` is `checks`, not
`K28ActualClassNumber`. The private producers had different depths. The paths
are computed, tested, and guarded by the fixed public relative location;

`../` is never used as a substitute. No private source, receipt, or default
output directory is hard-coded into this package.

## Requirements

* Native, unoptimized CPython 3.12, standard library only, with `python -B`.
  NumPy is not needed. Tests run on Windows with the workspace `.venv`
  CPython 3.12; portable examples below use `python3.12`.
* `ShortUnitCertificate/`, `UnitSaturation/residue_saturation.py`, the exact
  `K28ActualClassNumber/RESULT.md`, and the existing proof declaration named by
  `common.py` must be available at their public paths.
* `ShortUnitIndex/input-data.zip` has exactly `RelationInput.txt`,
  `v2minor.ids`, and `inact64.ops`. Its bytes are checked against the public
  short-certificate ZIP; individual content hashes are separately pinned.
  There is no independent epoch, alternative source tape, or hidden answer
  selected from a private q file.
* Either a newly obtained full base, or **explicitly opt in** with a path to a
  previously obtained full base. There is no implicit public or `.scratch`
  default. A supplied base's short pair, expanded digits, literal GP input,
  unit composition, exact valuations, rank-two determinant and old prime
  receipts are independently checked before new characters can be accepted.
* PARI/GP native executable 2.18.1 is required **only to obtain a fresh base**
  via the existing public `ShortUnitCertificate/replay.py` (`K28_GP` or `--gp`).
  The new q searches and independent verifier use standard Python only.
* Destination directories for base, search and report must be new. Nothing is
  silently replaced, reused, or deleted. Generated transcripts, JSON receipts,
  q values, weights, controls and base replay objects stay in private output,
  not Git. `K28_PYTHON312` may name an available CPython 3.12 executable to
  dispatch from another standard Python; otherwise Windows normally uses
  `.venv/Scripts/python.exe`, and POSIX normally `python3.12`.

Missing base, input ZIP, or shared public source is fatal with the missing path
and a nonzero return code. The scripts never create fictitious missing files.

## Commands

Run from the Elkies28 workspace. Use different NEW directory names from these
examples (the rehearsal directories already exist). `replay.sh` resolves the
workspace from its own **five** physical `cd ../` ascents, matching
`HERE.parents[4]`; it accepts any starting shell working directory. A Bash
invocation is supported, even on Windows (Git Bash or WSL with the workspace
`.venv/Scripts/python.exe`; WSL needs the standard `wslpath` converter for
absolute `/mnt/...` arguments). The actual default `.venv` interpreter is used
unless `K28_PYTHON312` explicitly names another CPython 3.12 executable.

### Shell self-test: ordinary .venv CPython, no GP

```sh
bash research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/replay.sh --self-test
```

Latest shell and direct self-tests returned **0**. The full following shell
route independently enumerates the complete base ten and independently creates
new 26-prime searches; it does not reuse a committed search log.

### Shell fresh-base mode (optional native GP is needed only here)

```sh
mkdir -p PRIVATE_EMPTY_OUTPUT
K28_GP=/actual/native/gp-2.18.1 bash research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/replay.sh --output PRIVATE_EMPTY_OUTPUT --gp /actual/native/gp-2.18.1
```

Choose an actually new, empty private directory. The default shell form
requires it to be empty and lets `ShortUnitCertificate/replay.py` create its new
base; the search/report receipt directories are also new. Omit `--gp` only if
`K28_GP` already names the native executable. `--gp` or its environment value is
for this fresh valuation replay, not optional hidden Windows-registered GP.
Missing Python, GP or base is a named error and nonzero return.

### Shell explicit pre-existing full base, no GP needed

```sh
bash research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/replay.sh --public PUBLIC_BASE_DIR --output PRIVATE_NEW_OUTPUT
```

In this optional form, `PRIVATE_NEW_OUTPUT` itself must not exist but its parent
must already exist; `PUBLIC_BASE_DIR` must be an explicit actual full base
(caller chooses it, never a shell default). A Windows example replaces the
former with `D:/Spaces/Lean/Elkies28/.scratch/short-unit-index-base-fresh`.
The shell then composes the same `run_game.py` source with fresh q searches and
independent replay. It never replaces existing results or fakes a piped exit
code. Direct PowerShell/Python commands below remain equally supported.

### Small source/layout rehearsal

```sh
python3.12 -B research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/self_test.py
```

Expected stdout is
`SMALL_PUBLIC_LAYOUT_INPUT_ARCHIVE_HASH_BOUND_AND_PROJECTIVE_ENUM_OK`, return
code **0**. An actual successful rehearsal returned **0**. This small test does
not itself prove saturation.

### Ordinary production: NEW fresh full base, fresh searches, independent replay

On Windows:

```powershell
.\.venv\Scripts\python.exe -B research\elkies28-rank\checks\K28ActualClassNumber\ShortUnitIndex\run_game.py --short-output .scratch\SHORT-base-new --gp "$env:K28_GP" --run .scratch\INDEX-search-new --output .scratch\INDEX-verify-new
```

Portable equivalent:

```sh
K28_GP=/actual/native/gp-2.18.1 python3.12 -B research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/run_game.py --short-output .scratch/SHORT-base-new --run .scratch/INDEX-search-new --output .scratch/INDEX-verify-new
```

This composes the original base replay without rewriting it. Base production
may use minutes; only q-search subprocesses have fixed time ceilings.

### Explicit reuse of the freshly obtained public base `10`

After it has been freshly obtained, the already reviewed test base is
`.scratch/k28-short-unit-certificate-public-10`. The optional `--public` mode
allows the requested public-chain replay (no search log/result is reused):

```sh
python3.12 -B research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/run_game.py --public .scratch/k28-short-unit-certificate-public-10 --run .scratch/INDEX-public-search-new --output .scratch/INDEX-public-verify-new
```

### Separate producer and independent verification

For a base just freshly obtained under `BASE_DIR` (never a default guessed
path), these are the direct commands corresponding to legacy uses of
`VerifyBoundedSaturation --run --short-output`:

```sh
python3.12 -B research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/SelectAndRun.py --short-output BASE_DIR --output .scratch/INDEX-direct-search-new
python3.12 -B research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/VerifyBoundedSaturation.py --run .scratch/INDEX-direct-search-new --short-output BASE_DIR --output .scratch/INDEX-direct-verify-new
```

`BASE_DIR` is a placeholder for an actual caller-supplied new base path. Use
`--expanded EXPANDED` only with `--short-output` to explicitly replay a
matching expanded source in another private run. To explicitly reuse a known
`PUBLIC_BASE_DIR`, replace `--short-output BASE_DIR` by `--public
PUBLIC_BASE_DIR`. A literal `--public` with no path fails argparse with code 2;
so does omitting both base arguments. Failure of one producer q or a missing
complete character never establishes saturation failure: it simply prevents a
bound acceptance.

### Optional: target a small q/search rehearsal

```sh
python3.12 -B research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/SelectAndRun.py --public .scratch/k28-short-unit-certificate-public-10 --output .scratch/INDEX-one-prime-new --min-prime 31 --max-prime 31
```

This returns from a successful producer q calculation, initially **0**, but
must not certify a bound. Verifying that incomplete run required **2**, with
`REJECTED: only complete character searches present repeated no mathematical
index exclusion`. Coverage is exactly ten old + 26 new = 36 primes, not merely
a claimed cutoff. Primes above the search cutoff are not silently searched
for this certificate.

### Optional small tests of an actual completed private run

```sh
python3.12 -B research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/self_test.py RUN_DIR BASE_DIR OUTPUT_DIR
```

All three paths are actual, caller-supplied paths. This caller-created new
`OUTPUT_DIR` holds only a toy negative control. `RUN_DIR` must have been made
by the current public source; an old source digest is correctly rejected.

## Exact ratio and what is actually checked

The existing exact `K28ActualClassNumber/RESULT.md` upper endpoint `U0` is

```text
1451310256733214017128944280541801381885646426241437839513412206944838449832108561889/8796093022208.
```

Together with the independently existing `2^20` class-number divisor
declaration and the exact public subgroup-log-determinant lower endpoint

```text
L = 1528509226852813063771127 * 2^129
  = 1040249475147937803726336662341884956998890751757720350646861824,
```

the ratio satisfies `(h/2^20)/I < U0/(2^20*L)`, whose floor is 151.
**This is not `I≤151`**: `R_U=I R` means an upper bound on `h R` creates
a paired class-multiplier/index bound, not an upper bound on `I` alone.
The upper log determinant is `1528509226852813063771128*2^129`. Saturation
at all primes through 151 does not rule out larger prime divisors.

Every q is proved prime by standard exact trial division. Each producer q
satisfies q = 1 simultaneously modulo 12 and its single new p and obtains a
split cubic. The verifier enumerates all p+1 projective representatives rather
than only two generators, reconstructs their independent residue characters,
hashes every canonical base stream and compares base module outputs. The
invalid-character negative control must fail at the character comparison, not
by a missing file or artificially altered return code.

Return code **0** for the *complete verifier* means all 36 index-prime
exclusions through the chosen cutoff 151 have been checked. A terminal receipt line is

```text
BOUNDED_CHARACTER_COVERAGE_COMPLETE old=10 new=26 all=36 bound=151
```

No `I=1` implication is available. A successful base-only replay remains
explicitly NOT full unit saturation, exact true regulator or class number.
A separately proved global index ceiling (or another full-unit generator
certificate) would be needed for that conclusion.

## Rehearsal status and timing

The exact final public commands, return codes, wall-clock timings and source
hashes are recorded in `RESULT.md`. Earlier debugging runs that failed the
negative-control path or contained stale source digests are not final success
evidence. Typical new-prime/production plus independent replay is about 90
seconds on the Windows host used, comfortably under five minutes; the entirely
fresh base-through-index chain was about three minutes. These are measured
observations, not a guarantee on different hardware.
