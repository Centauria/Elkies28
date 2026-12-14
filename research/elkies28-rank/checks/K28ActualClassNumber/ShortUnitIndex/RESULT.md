# Bounded short-unit characters — external arithmetic result

## Limitation first

**Only genuine short units accepted by the external finite-valuation checker,
together with finite-field p-saturation calculations, are covered. They are not
fundamental units until a corresponding global-unit object proves that. No
class number, true exact ordinary regulator, `hrows`, or global generation
conclusion is asserted here. These scripts return no new Lean theorem.**

The independent replay covers every relevant prime through **151**: ten old
primes and 26 new primes (36 in total), with all `p+1` projective classes for
each prime. With `R_U=I R` and `hR<HR`, the correct consequence of the
analytic data is `N*s*L<HR*I`, **not** `N*s*I*L<HR`. The ratio bounded by
`common.prerequisites(151)` is `(h/2^20)/I`, whose bound has floor 151, not
`I<=151` itself. Larger index primes remain possible. There is no proved index
upper ceiling, `I=1` conclusion or class-number corridor.

## What was actually rehearsed

All commands and outputs below are historical measurements on this public
source, not synthesized success manifests. Generated receipts remain private.
The small test and negative control do not in themselves prove saturation.

* The current direct CPython 3.12 layout/input check returned **0**, with
  `SMALL_PUBLIC_LAYOUT_INPUT_ARCHIVE_HASH_BOUND_AND_PROJECTIVE_ENUM_OK`.
* The new `replay.sh --self-test` route returned **0** through the workspace
  ordinary `.venv/Scripts/python.exe`, with standard `-B`; an explicit WSL
  `K28_PYTHON312=/mnt/d/.../.venv/Scripts/python.exe` rehearsal also returned 0.
  This tests exact path parents and all projective representatives only.
* Shell argument rejection rehearsals returned nonzero without claiming any
  arithmetic result: a missing output parent returned **2**; an unresolved WSL
  base passed to the Windows base guard returned **1**. `replay.sh` now converts
  `/mnt/...` arguments before passing them to that Windows interpreter.

### Full current shell replay (26 fresh searches and independent verification)

From the workspace at 2026-12-14 00:31:48 UTC:

```sh
bash research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/replay.sh --public D:/Spaces/Lean/Elkies28/.scratch/short-unit-index-base-fresh --output C:/Users/centa/AppData/Local/Temp/k28-public-shell-test-20261214/replay-1
```

This explicitly selected an already obtained full base; no native GP was
needed in that route. The shell created its own new output directory, producer
and verifier. Return code was **0**. All 26 new-q producer attempts returned 0;
`SOURCE_UNCHANGED True`. Independent verification took **23.766 seconds**;
the whole shell run completed in about **58 seconds** on the Windows/WSL host.
These are timings, not a hardware-independent guarantee.

The literal final markers were:

```text
NEGATIVE_CONTROL_TAMPERED_CHARACTER_REJECTED at verify_new:228
BOUNDED_CHARACTER_COVERAGE_COMPLETE old=10 new=26 all=36 bound=151
NO_I_UPPER_BOUND_OR_I_EQUALS_ONE; every index prime <=151 is excluded
NOT_A_NEW_FUNDAMENTAL_UNIT_OR_CLASS_NUMBER_CLAIM
VERIFIED_ARITHMETIC_RECEIPTS_NO_CLASS_NUMBER
```

Base checks reconstructed `support=78455` literal weights, `norm_rows=149155`,
matched compact-expansion digest `d2fb5c3ebc7277c4884c2dd686743413b8e0fdfb229617da1460950afd7c7246`,
raw GP input `8815e821f3f4a09248698d8e3eaaeef5a93e6f4199f14e77f2bca2e8a64fdac4`,
adapted pair `cfb68ed5d76201e33bff8b7b3a50fff5f42b358701deaa566b9d2601dde8c476`;
both candidate groups had absolute rank-two determinant one. These identities
check the same actual short-unit base, not arbitrary input weights.

### Independent second full current run

An additional independent verification used the source before only small
missing-path error-message/docstring improvements, and before the shell/doc
addition. From the workspace:

```powershell
.\.venv\Scripts\python.exe -B research\elkies28-rank\checks\K28ActualClassNumber\ShortUnitIndex\run_game.py --public .scratch\short-unit-index-base-fresh --gp "$env:TEMP\k28-native-pari2-88c4bcad346a\gp64-readline-2-18-1.exe" --run .scratch\lead-short-unit-index-search-20261214 --output .scratch\lead-short-unit-index-verify-20261214-01
```

The intentional producer/verifier source-immutability guard correctly blocked
changing sources during that first attempt; its private summary was not counted.
The successful fresh rerun was:

```powershell
.\.venv\Scripts\python.exe -B research\elkies28-rank\checks\K28ActualClassNumber\ShortUnitIndex\VerifyBoundedSaturation.py --run .scratch\lead-short-unit-index-search-20261214 --public .scratch\short-unit-index-base-fresh --output .scratch\lead-short-unit-index-verify-20261214-02
```

RC **0**, 26 complete searches accepted, all projective classes matched, with
verifier time **24.391 seconds** and correct character-tamper rejection. Its
complete markers agreed with the later shell full replay, including
`NO_I_UPPER_BOUND_OR_I_EQUALS_ONE`. The final small edits do not rerun old
hashes under a new name: use the source rows below for the present source.

## Present source/input identity

These are actual byte-count/SHA-256 hashes of named files, not a generic fake
run manifest or proof log. The three-file ZIP hash is additionally matched at
runtime to the public short certificate archive, not used as a prediction key.

| File | SHA-256 |
|---|---|
| `SelectAndRun.py` | `8918b749784a67093f1151f5c5aaebb3a4d4917b1ca303638c3de4a28d7a5475` |
| `VerifyBoundedSaturation.py` | `df40b75354b3ba00530f67d93940513f730e1d321cb05109f8941baddc11e286` |
| `common.py` | `c452d6c2a1ac77a905be35f474fd9f25850c87358f38989aa7db4f683067a335` |
| `run_game.py` | `4b6c16bf94339033781595fce2bb1fc03f281e06302a674e6d99c94e543c0f21` |
| `self_test.py` | `f73e5055510df470b6fbd26e3b344d6c67f436b6b9d796875545cdb6a6c43ea5` |
| `replay.sh` | `db89efea91d9d3317167040278204203c4b5d73b20cd96019b6ec043fcda1ac4` |
| `input-data.zip` | `48bfc0f9197e535673e663307e681f8a032eb4a21975b6802a5bb162f8a0b89a` |
| `README.md` | `93929e5cd1ddf9bd1a4f3a85c5ea8febe9bf0beacfa81c47568ad8ff01f76ba4` |

The code/input identities in this table are for the present source; a
subsequent comment-only clarification in `common.py` changed only its own
identity from the one at the current shell rehearsal. `RESULT.md` itself is not
recursively hashed here; it is a human report, not an alleged reproducibility
manifest. The present internal results source identity (the three executables'
source/input hashes plus sealed public sources and tape) is
`2571acf4ac7ddf33831b0deab08aac1ec6b5cb4f44e70b3a9c3af76c055ab3f3`.
The independent run `02` used source identity
`e3c5225720ad582a450bb7412a716116ed5e47ca6aca8a375838cfe4d10ab20f` before the
small subsequent path-error/docstring edits; neither identity is silently
relabeled as the other.

The three exact entries are `RelationInput.txt`
`2cc1ec511aa82086c32fc68e846ed05f12a965a91cdff16ef122ccb0324a4c1a`,
`v2minor.ids`
`455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f`, and
`inact64.ops`
`3e74455a4149990d3ee4c5dcfb6d32f9e6f3d93c42ad251caa8d3cf5f56a8236`.

## Source/base boundary

The public source lives only in `ShortUnitIndex/`; no proof, lakefile or shared
`ShortUnitCertificate`/`UnitSaturation` file was altered by this packaging work.
The full base is composed by calling a freshly obtained or explicitly named
existing `ShortUnitCertificate` base, not by fabricating an independent public
function without the external valuation receipt. `../` parent traversal is
computed exactly; Bash likewise uses five physical ascents and Python uses
`HERE.parents[4]`. There is no implicit private path or committed log.

Fresh base creation uses native PARI/GP 2.18.1; all new search/verifier steps
use plain CPython 3.12, no NumPy dependency or external numerical table. The
README contains the exact fresh-base and optional existing-base commands.
