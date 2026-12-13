# Bounded short-unit saturation — measured external arithmetic result

> **Correction (2026-12-13):** independent audit correctly denied the previous
> draft's `I<=151` and `I=1` inference. With `R_U=I R` and `hR<HR`, the actual
> inequality is `N*s*L<HR*I`, not `N*s*I*L<HR`. This component still certifies
> global ring units and all index-prime exclusions through 151, but the unknown
> index can have larger prime factors. No exact regulator or class corridor is
> thereby supplied; global saturation remains **NOT YET**. See the companion
> `../FullUnitIndex/RESULT.md` for the detailed corrective arithmetic.

## Bounded script arithmetic

For the two explicit short-unit rows in the independently replayed base, the
final public verifier independently established **all finite-field projective
character exclusions at every prime through 151**: ten base primes
2, 3, 5, 7, 11, 13, 17, 19, 23, 29 and 26 new odd primes
31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
109, 113, 127, 131, 137, 139, 149, 151. Thus all 36 relevant primes are covered.
The exact rational derivation under `common.prerequisites(151)` bounds the
**ratio** of the class multiplier `h/(2^20)` to the unknown index `I`.
The ratio is below a number whose floor is 151; this is not a bound on `I`.
No double insertion of pi or another pre-analytic factor occurs, but the
correct denominator placement is essential.

**Only genuine short units accepted by the external valuation checker, together
with this p-saturation arithmetic, are considered. They are not fundamental
units until a global-unit object proves that. No class number, `hrows`, true
ordinary regulator or global generation conclusion is asserted here.**

Accordingly the result is: in the checked complete global unit lattice,
the unknown index has no prime factor at most 151. The report does not
construct a full-unit theorem, an exact ordinary regulator, an ordinary
class-number theorem, an `hrows` conclusion or a new Lean proof. A future
global index ceiling of at most 151 would permit `I=1`; no such ceiling is
assumed or established here.

## Final actual command and return codes (CPython 3.12.14, `-B`)

All commands were run from `D:\Spaces\Lean\Elkies28` after the source under
this directory was unchanged. They use only standard Python for the new
character producer/replay. Generated transcripts and receipts are deliberately
private under `.scratch`, not a committed manifest/source bundle.

### 1. Small source/layout check

```powershell
.\.venv\Scripts\python.exe -B research\elkies28-rank\checks\K28ActualClassNumber\ShortUnitIndex\self_test.py
```

RC **0**; exact marker
`SMALL_PUBLIC_LAYOUT_INPUT_ARCHIVE_HASH_BOUND_AND_PROJECTIVE_ENUM_OK`.

### 2. Fresh full base -> fresh searches -> independent verifier

```powershell
.\.venv\Scripts\python.exe -B research\elkies28-rank\checks\K28ActualClassNumber\ShortUnitIndex\run_game.py --short-output .scratch\short-unit-index-base-fresh --gp "$env:TEMP\k28-native-pari2-88c4bcad346a\gp64-readline-2-18-1.exe" --run .scratch\short-unit-index-package-rehearsal5 --output .scratch\short-unit-index-package-verify5
```

Fresh base, composition and all three q-search stages were rehearsed. The base
itself succeeded; its existing public replay returned exact finite-valuation
zero, unit composition/absolute norms, the rank-two determinant and the ten
old prime exclusions. It did not declare full unit saturation or class-number.

This run occurred during source development: an intentional later source
improvement made its private q-search producer fail its source-immutable guard
with RC **1**. It therefore counts as rehearsal of a fresh full base and a
correct source-stability rejection, **not as final verification success**.
An earlier fresh-base final verifier was never used to whitewash this stale
source. Final complete producer and verifier were then freshly rerun below.
Native PARI 2.18.1 used above is only a path to the existing public base
replay; the source's new computations do not require it.

The next, unchanged-source end-to-end run used the now freshly obtained base
above, with explicit `--public` opt-in rather than silently assuming it:

```powershell
.\.venv\Scripts\python.exe -B research\elkies28-rank\checks\K28ActualClassNumber\ShortUnitIndex\run_game.py --public .scratch\short-unit-index-base-fresh --run .scratch\short-unit-index-final-search --output .scratch\short-unit-index-final-verify
```

RC **0**, measured wall-clock **95.8992877 seconds**. Private producer records
`START_UTC=2026-12-12T22:42:15.555877+00:00` and
`END_UTC=2026-12-12T22:43:11.752692+00:00` (26 successful searches and no
attempt failures; public source unchanged). The independent replay then began
at `2026-12-12T22:43:50.890505+00:00` and reports
`VERIFIER_ELAPSED_SECONDS 39.047`. Every one of the 26 p+1 checks matched the
independent modular computation, three exact base/GP/expanded streams were
identical, and the deliberately altered p-th root was rejected. Concrete last
lines:

```text
NEGATIVE_CONTROL_TAMPERED_CHARACTER_REJECTED at verify_new:226
BOUNDED_CHARACTER_COVERAGE_COMPLETE old=10 new=26 all=36 bound=151
NOT_A_NEW_FUNDAMENTAL_UNIT_OR_CLASS_NUMBER_CLAIM
VERIFIED_ARITHMETIC_RECEIPTS_NO_CLASS_NUMBER
```

Sources and the base's valuation receipt are bound into the producer plan at
runtime; the report is not accepted merely because it claims success.

### 3. Direct independent verifier against existing public `10` base replay

```powershell
.\.venv\Scripts\python.exe -B research\elkies28-rank\checks\K28ActualClassNumber\ShortUnitIndex\VerifyBoundedSaturation.py --run .scratch\short-unit-index-final-search --public .scratch\k28-short-unit-certificate-public-10 --output .scratch\short-unit-index-final-direct
```

RC **0**, measured wall-clock **39.9052029 seconds**, same arithmetic coverage
and actual negative-control rejection. This public copy's three base rows,
raw GP stream, exact logarithms and old characters matched the newly obtained
base for the relevant operations. No refreshed base production was silently
reused in place of this explicitly named path.

### 4. Optional self-test plus independent control

```powershell
.\.venv\Scripts\python.exe -B research\elkies28-rank\checks\K28ActualClassNumber\ShortUnitIndex\self_test.py .scratch\short-unit-index-final-search .scratch\k28-short-unit-certificate-public-10 .scratch\short-unit-index-final-selftest
```

RC **0**, ending `OPTIONAL_CAPTURED_RUN_AND_NEGATIVE_CONTROL_REPLAY_PASSED`.

Negative/guard rehearsals: one-prime producer RC 0 when successful, but its
incomplete independent verification RC **2**; a literal argument-free
`--public` RC **2**; missing fresh base RC **1**, specifically
`FileNotFoundError: .scratch\path-that-does-not-exist`; out-of-bound p=157
RC **1**, specifically refusing to assign it to the present 151 certificate.
There is no fallback success code for a missing path or an incomplete cover.

## Actual source and input identity at final run

This is a simple report of actual SHA-256 values, not a fabricated immutable
JSON manifest. The third-party source inputs are separately hashed at runtime;
source modification after plan creation prevents final acceptance.

| Public source file | SHA-256 |
|---|---|
| `common.py` | `601593bfc04d1d22e1fecb824c90a376b4e90ddb78546fd46b680948fbb1efc1` |
| `SelectAndRun.py` | `373731de50fc670bea2967f388dd605a861b7a52544f4da54d6b0ebb2aa6419f` |
| `VerifyBoundedSaturation.py` | `bc94f37441a98b2dc87207bab197b70af16302ec1e82e1163393a25549f620be` |
| `run_game.py` | `4b6c16bf94339033781595fce2bb1fc03f281e06302a674e6d99c94e543c0f21` |
| `self_test.py` | `f19d0c9488f3898ca930e7dafb115a110369bc909705b259310a704a19d50601` |
| `README.md` | `bb71572267f00844de443cc33719cc507e865cd9abd0361a627f59e13bcb7abb` |
| `input-data.zip` | `48bfc0f9197e535673e663307e681f8a032eb4a21975b6802a5bb162f8a0b89a` |

The private runtime `source_digest` (named script hashes, three raw archive
members and exact shared public inputs) is

```text
f2985548ce77dbac04130a9f6a829e961e3c338cc68809b03cd233206d1e6573.
```

Zip entries/sha256:

* `RelationInput.txt`: `2cc1ec511aa82086c32fc68e846ed05f12a965a91cdff16ef122ccb0324a4c1a`;
* `v2minor.ids`: `455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f`;
* `inact64.ops`: `3e74455a4149990d3ee4c5dcfb6d32f9e6f3d93c42ad251caa8d3cf5f56a8236`.

The ZIP was copied byte-for-byte from the independently existing public
short-unit source; no source from the original audited private directory
remains a required runtime input. In particular this is not a q-answer JSON,
README text being mistaken for proof, or precomputed source manifest.

## Source boundary

All new code, tests, one copy of the three-file input and these instructions
are under this NEW ONLY public directory. I have not changed a proof, lakefile,
shared `ShortUnitCertificate` or `UnitSaturation` maintenance source, or any
other public document. No `.scratch` file, q-search log, synthetic manifest or
private receipt has been placed in the public source.

These records demonstrate that this source survived own small and full
rehearsals. User/root may independently rerun the entire public chain with
fresh directories and the complete base `--short-output` route in README.md.
