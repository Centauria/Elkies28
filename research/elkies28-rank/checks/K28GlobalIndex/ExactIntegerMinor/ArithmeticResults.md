# Exact scalar and complete primitive replay results

## Verified run: external arithmetic, no renewed determinant

Run date: 2026-12-12T23:24:03.936423Z–2026-12-12T23:24:41.817797Z (2026-12-13 in local Shanghai time). Parent/lead review remains authoritative; this file records what agent-10 actually ran, not a new kernel check.

Command: `.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28GlobalIndex/ExactIntegerMinor/ScalarReplay.py --scalar --full --sign` with the exact command arguments from `ArithmeticReplay.md` (private output name `.scratch/k28-scalar-arithmetic-verified-20261213-v1.json`).

Run status: `REPLAY_STAGE scalar=1 full=1 sign=1`, shell exit 0, native compilation and native execution each exit 0. Report output `REPLAY_RESULT exit=0 sha256=c1732c9f4c30d1f1dc1d68af6944f8ecfc1acb803ebae0b87a37c48bf1865227`. Actual console is `.scratch/k28-scalar-arithmetic-verified-20261213-v1.console.txt`, SHA `bc1efb8a51734bf0f91fa0fe1c2595269b90e25f5575faf83abc4105e75caf4b`.

The report contains real measured native elapsed **0.050495500006945804 seconds**, `start_utc=2026-12-12T23:24:41.690567+00:00`, executable stdout **21,489 bytes**, and `stderr=""`, `compile_stderr=""`. This is the *integer scalar* operation only; it is not 16 hours of determinant work nor a shortened determinant claim.

### Arithmetic findings

| Checked item | Result | How obtained |
|---|---:|---|
| Exact scalar quotient | `Q=1048576=2^20` | Recomputed using native FLINT `fmpz_tdiv_qr`; exact remainder zero |
| Exact signed product | `det_B+D*Q=0` | C `fmpz_mul`+`fmpz_add`, plus independent Python `D*Q` addition and Euclidean `divmod` |
| Core sign | `det_B+det_core=0` | Python exact signed decimal arithmetic; C `fmpz_cmp` against separately supplied core scalar |
| `det_B` bit length | 35,599 | Exact integer |
| D bit length | 35,579 | Exact integer |
| Primitive coefficients consumed | 78,261 | Whole `K28PRIMITIVE1` data, not only a receipt marker/prefix |
| Polynomial gcd | 1 | Python arbitrary-precision gcd |
| Bezout nonzero support | 1 | Exact supplied scalar identity `u*D+sum_j(v_j*c_j)=1` |
| Original row relation | Zero at **all 92,638 original columns** | Original sparse A indexed by supplied original-row map; arithmetic `-D*A[4]+sum(c_j*selected_row_j)` |
| Modulus | 1,000,000,007 | Primality verified independently in Python for the scalar comparison |
| Signed ratio residue | -1,048,576 | Python exact modular arithmetic; congruent `998951431 mod p` |
| Core residue | `280310566` | Python decimal remainder, compared to original modular computation |
| Selected B residue | `719689441` | Python decimal remainder, compared to original modular computation |

Boundaries explicitly set in JSON: `fresh_integer_determinant=false`, `algorithmically_independent_integer_determinant=false`, `fresh_full_core_modular_determinant=false`, `fresh_source_unit_tape=false`; `fresh_exact_scalar_division=true`, `fresh_exact_D_times_Q=true`, `fresh_original_row_relation_columns=92638`.

A receipt parse is not an algorithmically independent determinant. The previous FLINT commodity-eight-thread integer determinant result is a **given exact decimal input**; `.scratch/k28-flint-determinant.py` was the root's separate exact raw scalar division/residue check. The current fresh C and Python operations verify the quotient/product from that payload, not the matrix determinant itself. Any future same-source FLINT rerun must be labeled **exact rerun, not algorithmically independent**.

The original modular payload came from genuinely different FLINT builtin `nmod_mat_det` and an explicit classical-LU diagonal/permutation product at its original run. `ScalarReplay.py` does not rerun those large matrix operations here. Existing modular numbers are compared by modular arithmetic against decimal scalar candidates; no duplicate receipt hashes were interpreted as algorithm independence.

## Final source identities (complete lowercase SHA-256)

At **exactly the successful replay**, the JSON directly records C source and linked runtime/exe hashes. The Python implementation was subsequently grammar-hardened (same exact arithmetic, same native source and pinned inputs); positive original scalar syntax and all negative controls were then actually re-executed. The all-stage large row-relation report and native C source identity were not rewritten or relabeled as that frozen run. The final code and evidence hashes are listed separately under the final audit section below.

| Added source file | SHA-256 |
|---|---|
| `ScalarArithmetic.c` | `bdf8385450a4a49938e8674bb237b89b896091113883d0330472a2145a4c0f78` |
| `WitnessArithmetic.py` | `f1736e8d8e61844aa6b64fdd7af67fa4b18f2f29c8b2e1e80a9eb2c1ce792514` |
| `ScalarReplay.py` | `ac2a01e705278c7da4ac5b45572f10e254b5002fba53da696979a148b50c3672` |
| `WitnessArithmeticTests.py` | `c3705349bfb88ecfc44e36ea580495b0c1403f2fe34e59ab9d73acf60b63e7c5` |

Temporary produced artifacts:

- Fresh native PE before execution: `87284a67c1defeb8c71ee8c1c3ae8a3191a656d714f85c70513f1c3e5c27059b`.
- **Raw arithmetic output payload** (fresh `DET_B`, `D`, `Q`, then raw equation label): `dbdee7e11897dba0df59d819221b3d5a6b8de0336ae9c02a5228d2dad4e6029c`. It is independently parsed and remultiplied in the same run before a JSON report is allowed.
- Whole final JSON (8,140 bytes): `c1732c9f4c30d1f1dc1d68af6944f8ecfc1acb803ebae0b87a37c48bf1865227`.
- Decimal digit-only canonical `det_core`: `61fb13c6b3819e42a90dc77e58ed3fc8cf369d972a193ce5c5d12d1d746c7cd0`.
- Decimal digit-only canonical signed `det_B`: `3f1be89ce99cf2bf51deefc10f66dff91a02684564ff3e31df834ba8e217ce01`.
- Decimal digit-only `D`: `5e4c9ac0b58a65e0c0b420c279f43a5d5689eabc382411dca4dd84ae62918a44`.

The private temporary .exe and raw four-line payload are deleted after the subprocess+checker completes; their complete at-run bytes are identified above. The final JSON retains full command, timings, runtime and identities. A subsequent execution will generally have a different PE hash due to path/build-id and a different JSON hash from timestamp/temporary path; the arithmetic decimal and coefficient identities should remain unchanged.

## Input/toolchain identities

| Existing pinned raw evidence/toolchain | SHA-256 |
|---|---|
| Completed eight-thread full core integer receipt | `756a2ea017d7414b0221d52d84827cbd1fdd2b5c58a15bc0f309f5ed512fd42e` |
| Whole `K28PRIMITIVE1` payload (**840,306,742 bytes**) | `ecd6f8d14f82820e2311884c18c60ccb94e94620a05753ca36d3c193da45f3ab` |
| Original-row `K28ROWS1` map | `455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f` |
| Original sparse 149,155 × 92,638 A matrix | `64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45` |
| Original modular payload | `1e33ed64259529305f2a6049d39270ada7ef3c40d871984b5ee9ca846c859e27` |
| `det_core` + exact `det_core_bits` separate scalar excerpt | `57b391335b931b13b1b6115d874d8a4b0068e45f42638621bb8b5a0900360721` |
| Linked reviewed full arbitrary-precision import library | `48689df43dd4c13b2f02c1ae19daecd6e9164621820b439325b1c6b9467d63f8` |
| Runtime `libflint.dll` | `4bca5d3911ae14714ec45e6cfb7436e74598e5b557beeb03dd728d1d7eee45d8` |
| Included `flint.h` | `b6c28ba42a0eb5e6cdfd67dacf491c5b374f7f23da1ebf2fc1065148e029e132` |
| Included `fmpz.h` | `506389bb5ea90f98387b58154ad335e47f5007a4f5ce75371bde80aadcb36594` |
| Historical root `.scratch/k28-flint-determinant.py` | `362f29d88ef8482c6cf6d5b8ce729c0b4041aa66d6831f10fc422cffdc36d340` |

All paths are the explicit ones shown in `ArithmeticReplay.md`. The exact `.scratch/k28-root-index-review/public-source-complete-20261211-183407-358/prepared/actual.sparse` and `.scratch/k28-odd-primary-index/inputs/source.sparse` had same SHA (`64b1e77c...6d45`); the full verified run uses the original source.sparse path. There are **149,155 rows** in that matrix and the selected original-row ID map has 92,638 strictly increasing entries. Receipt original core size/nonzero schema is `15746/11987260`. Fresh arithmetic does not silently reinterpret local retained-order core offsets as original sparse column IDs.

The actual runtime is **only** `.scratch/k28-index-determinant/toolchain/runtime/libflint.dll`, together with companion DLLs there; earlier incidental `libflint-28.dll` statements were rejected after an actual file listing, and the apparent empty switch8 runtime alone was not used as evidence. The specified runtime and dependency flags in this replay must resolve to the same directory. No DLL was renamed/copied/linked to a nonexistent 28 alias. The import .lib is the arbitrary-precision-compatible library, not the nmod-only import surface. The linked calls needed by scalar replay have actually linked and executed.

Compiler: `clang version 23.1.7 (https://github.com/llvm/llvm-project 6532c21545b74e8dbc62183785d397da73e2442e)`, located `C:\Users\centa\scoop\apps\llvm\current\bin\clang.EXE`; exact compile args are in report. Python 3.12.14 came from the workspace .venv interpreter using `.venv/Scripts/python.exe -B`. No nonstandard Python packages are imported by the added algorithms; `uv` just selects the environment; `-B` avoids generation of bytecode. Native source passes `clang -fsyntax-only -std=c11 -Wall -Wextra -Wpedantic -Werror -Wno-system-headers -isystem <explicit FLINT include>` with zero warnings. Added all-stage replay requires actual compile stderr empty as well, so the final run is not inflated by a printed compile success alone.

## Negative controls

Command `.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28GlobalIndex/ExactIntegerMinor/WitnessArithmeticTests.py` returned **0** in the same frozen-run wrapper. Private log `.scratch/k28-negative-controls-frozen.txt`, SHA `c449aebb66aad331bfbddf648dd16dd90200815bb1af727e284f5d23802479cd`.

Controls include tiny correct positive arithmetic examples together with wrong quotient, sign, zero numerator/denominator, false pinned hash, bad modular bound/modulus support, raw `DET_B`/D/Q mutation, truncated LF, extra field tokens, input modular field/residue identity corruption, reduced primitive structure, noncanonical `-0`, leading zeros, spaces, underscore, full-width Unicode digits and embedded newline decimal. The subprocess with missing exact input returned nonzero **and did not create its intended report**. Read the actual log above for the exact executed rejection list.

`WITNESS_NEGATIVE_CONTROLS_OK payload_and_grammar_only=1 integer_determinant_recomputed=0` means the test routines reject improper payloads. None of these tiny controls demonstrates a full determinant check; that is not their role.

## Non-success history not presented as success

Earlier attempts failed for identifiable parser/metadata/toolchain reasons. Their intended JSON output paths do not become success evidence by merely redirecting a command console. Examples:

- Scalar arithmetic process exit 1, `K28_SCALAR_ARITHMETIC_ERROR det/scalar field order or boundary mismatch` (overly strict and subsequently corrected scalar ordering logic).
- Process exit 1, `bad root original core bits` (the original raw excerpt has two exact fields `det_core` and `det_core_bits`, not a decimal-digit annotation; read actual two-line grammar and check `fmpz_bits`).
- Early combined run `K28_PAYLOAD_ARITHMETIC_FAILED ...` due to literal relation with mathematical spaces being incorrectly treated as a two-field row.
- Unsupported original runtime deduction `completed eight-thread runtime must supply libflint-28.dll`; that DLL did not exist according to directory enumeration and this correction was communicated with flint-replay. Current successful executable used `libflint.dll` only.
- One mistyped script path `K28Global1ndex` returned exit 2, no computation.

The genuine pre-final full stages success (return 0, `.scratch/k28-scalar-full-result-success-2.json`, SHA `1ea95d327812fc1c9c3939cd1dae75fe90999b681991bed35228f7765a1a9ab9`) preceded warning cleanup; it verifies the same numerical relations but is not the frozen-final code hash. It is **not** counted as a new determinant or an extra independent algorithm. Use the frozen-final v1 identities above. An even earlier standalone primitive arithmetic run also returned 0 for 78,261 coefficients/gcd/Bezout/92,638-column relation; that was not combined scalar evidence.

No prior interrupted single-thread determinant procedure was counted as rerun success and no full fresh determinant was launched by this agent. All mathematical conclusions remain limited to what the report says.

## Final audited source and grammar rerun

A final review tightened the **parsers**, without changing the exact arithmetic algorithm or the C/native/input bytes whose all-stage replay is recorded above:

- rejected noncanonical `det_core_bits` using the same `integer()` decimal grammar rather than permissive `int()`;
- rejected incomplete receipt lines and duplicated `RELATION`/receipt fields and recognized the two actual two-word annotation lines (`exact_Q_strict_bound_status` and `NO_LEAN_CLAIM`) without losing the relation text;
- canonicalized the selected original-row ID framing to exact ASCII/LF, no whitespace trimming.

These changes alter source hashes but not input, full matrix, coefficient, quotient or scalar hashes. The successful historical all-stage hash cannot describe the later Python source hashes; it remains an accurate record of the earlier run. Final verified current file SHA-256 values:

| Present file | SHA-256 |
|---|---|
| `WitnessArithmetic.py` | `50fa0bdd32368d4c8ba2a7e0379fa871ed83a3f803e9ec3bda6f039b54bee8a5` |
| `WitnessArithmeticTests.py` | `ac8de2d85c5a9826974364250b30af552a638503c4908ee8221d9a5f9aefcfba` |
| `ScalarReplay.py` (unchanged) | `ac2a01e705278c7da4ac5b45572f10e254b5002fba53da696979a148b50c3672` |
| `ScalarArithmetic.c` (unchanged) | `bdf8385450a4a49938e8674bb237b89b896091113883d0330472a2145a4c0f78` |

The final test command and a following standalone original-receipt/core-excerpt check were chained with the first script's actual return code. Both returned **0** for the successful final attempt, leaving `.scratch/k28-final-arithmetic-controls-4.txt`, SHA-256 `1a9499f76b6ca5da69137676cebc27122815f09cfaa72053632bc2e177a69e77`. Its 36 lines contain the exact `WITNESS_NEGATIVE_CONTROLS_OK ... integer_determinant_recomputed=0`, the added canonical-core and row-ID negative controls, `RELATION_DIRECT_DECIMAL det_B_plus_det_core=0`, correct residue/direct-decimal checks and the original pinned input hashes. It does not claim any determinant computation.

The earlier final-audit attempt `.scratch/k28-final-arithmetic-controls-2.txt` returned 0 before the last receipt-annotation parser diagnostic. `.scratch/k28-final-arithmetic-controls.txt` and `.scratch/k28-final-arithmetic-controls-3.txt` were **nonzero** test attempts: the former stopped on an intentionally Unicode test being incorrectly written as ASCII; the latter's negative controls passed but the subsequent root-receipt check found a mistaken expected annotation word count. These logs remain, have not been rewritten as success, and are not used as final success evidence. The corrected final test source and process both passed. The full report/native and grammar/control stages are deliberately distinguished in these hashes; root will independently run the final current-source replay.
