# Python-only replay entry points

The branch-local shell wrappers written for this work are retired. The matrix
certificate uses `../K28GlobalIndex/replay.py`; the literal two-primary proof
chain uses `../K28LiteralTwoPrimary/replay.py`. The current CRT commands below
are independent bounded utilities, not an assertion that the 1381-prime CRT
campaign finished.

## Requirements

A native Python 3.12 installation suffices to read the sources and run the integer
self-test. The repository root pins this in `.python-version`; `uv` recognizes
that file, but is not required. No `uv`, PowerShell, POSIX shell, WSL, or
third-party Python package is required. The earlier matrix replay used a
CPython 3.14 executable; Python 3.12 is the compatibility target for the source
delivery and its subsequent validation.
`uv run --no-project python -B` is only a historical launcher. Building or
checking a C++ arithmetic component additionally requires the documented native
compiler/library installation, which the driver fails to find explicitly rather
than silently fetching or substituting a WSL executable.

## Commands

```sh
python -B research/elkies28-rank/checks/K28CRT/replay.py --selftest
python -B research/elkies28-rank/checks/K28CRT/replay.py --help
python -B research/elkies28-rank/checks/K28CRT/ReplayNative.py --row-check-directory INPUT_PARENT --row-inputs MATRIX ROW_IDS FULL_OPS ROW_CERT --build-dir NEW_PRIVATE_BUILD
python -B research/elkies28-rank/checks/K28GlobalIndex/replay.py AUTHENTICATED_INPUTS NEW_OUTPUT
```

`ReplayNative.py --row-check-directory DIR` uses its four documented legacy
names (`source.sparse`, `minor.ids`, `all.ops`, `extra4.cert`). `--row-inputs`
avoids implicit filename aliases for the delivered certificate bundle (its
matrix is `source.sparse`, minor is `v2minor.ids`, full tape is `inact64.ops`,
and primitive certificate is `dixon-extra4-full.cert`). All four paths must be
explicit in that order. See `../K28GlobalIndex/RESULT.md` for the actual bundle
location, identity, and non-Windows limits.

`FlintLane.py` now invokes `FlintOne.py` for reviewed POSIX lanes and uses a
native direct executable chain on Windows. `FlintReplay.py` pins
`FlintOne.py`, not the removed shell file. This preserves the arithmetic
receipt's tab-separated schema; an old build directory with shell-file pins
must not be relabelled a new Python replay. `crt_one.py` requires all campaign,
matrix, row and operation paths explicitly and works on one prime only.

## Replay checks performed after migration

- `ReplayNative.py --row-check-directory .scratch/k28-odd-primary-index
  --row-inputs .scratch/k28-odd-primary-index/inputs/source.sparse
  .../v2minor.ids .../inact64.ops .../dixon-extra4-full.cert --build-dir
  .scratch/k28-odd-primary-index/native-python-gmp-20261211-025509-798`.
  Started `2026-12-11T02:55:09.8009203Z`, ended `2026-12-11T02:55:17.9996113Z`,
  exit **0**. A direct native CPython invocation built the native clang/GMP
  verifier, passed its ABI selftest (GMP 6.3.0), and printed
  `EXACT_ORIGINAL_ROW_ORDER row=4 denominator_bits=35579 original_columns=92638
  residual_coefficients=9954`. No shell, WSL, `uv` command, cached CRT
  determinant, or ordinary class datum entered this check.
- `python -B .../replay.py --selftest` directly with the same native CPython
  returned `SELFTEST_OK integer_crt+direction+partial_range+permutation`,
  exit **0**. This is a tiny arithmetic selftest, not a completed CRT replay.
- Repository Python is pinned to 3.12 by `.python-version`; `pyproject.toml`
  has `dependencies = []`. `uv sync --locked` created a local CPython 3.12.14
  environment and installed no third-party Python packages. Its `--selftest`
  succeeded. All 34 Python sources in the CRT, global-index and literal-proof
  directories passed explicit `compile(...)` checking with 3.12, not just 3.14.
- A further complete primitive-row check under Python 3.12.14,
  `.../ReplayNative.py --row-check-directory ... --row-inputs ...`, started
  `2026-12-11T03:10:11.6692452Z`, ended `2026-12-11T03:10:17.9579521Z`,
  exit **0**, and repeated the same exact all-column primitive result. The
  launcher used `uv run --python 3.12 --no-project python -B`; that is a tested
  launcher, not a dependency of the Python implementation.
- Direct Python syntax compilation of all new wrappers passed; parser-only
  help/invalid-argument checks passed. No receipt was counted for those checks.
- Two earlier attempts were rejected before arithmetic: the first lacked an
  import and the second incorrectly assumed the generic input-bundle names
  `minor.ids`, `all.ops`, `extra4.cert`. The fixed interface above requires
  and checks the four actual paths. Neither failure is a numerical receipt.

The script hash table is in the accompanying receipt at commit time. No JSON,
cache, binary, build directory, or execution log is part of this source
delivery.
