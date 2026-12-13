# Scalar and primitive replay: scope, commands, identities, and boundaries

**Status: external arithmetic witness checking, not a Lean theorem or a fresh determinant computation.** These notes describe the added `ScalarArithmetic.c`, `WitnessArithmetic.py`, `ScalarReplay.py`, and `WitnessArithmeticTests.py`. They do not describe `IntegerDeterminant.c`, `QuotientCheck.py`, `replay.py`, `NativeApiTest.c`, or the general replay documentation as owned by this arithmetic task; those remain separate files with their own provenance.

## 1. What the added code actually calculates

### Native scalar stage

`ScalarArithmetic.c` uses only FLINT arbitrary-precision integer operations (`fmpz_set_str`, `fmpz_tdiv_qr`, `fmpz_neg`, `fmpz_mul`, `fmpz_add`, `fmpz_cmp`, `fmpz_bits`).

- It reads the complete **det_B decimal**, with the negative sign, from the selected scalar input.
- It reads **D** from the primitive payload's literal `denominator` line.
- It computes `Q=-tdiv(det_B,D)` itself using FLINT `fmpz_tdiv_qr`, explicitly requires zero remainder, then in C computes `det_B+D*Q`.
- `Q=1048576` is an output compared with an observed fact, **not** the quotient supplied to compute det(B).
- It does not call `fmpz_mat_det` or `fmpz_mat_det_modular_given_divisor`. It does not read an input `abs_detB_over_d_exact_null_rem` to determine `Q`; it does not regard a receipt `STATUS`, `RELATION`, or `NO_LEAN_CLAIM` marker as a calculation.
- With the core scalar excerpt, `fmpz_cmp(core,-det_B)==0` is also performed. The decimal `det(core)` is another scalar input, not an independently recomputed determinant. The independently computed `Q` is obtained before this comparison.
- Native output consists only of the four raw lines `DET_B`, `D`, `Q`, `EXACT_PRODUCT=...`. A successful report is created only after measured process exit 0 and a second, independent multiplication/division in Python.

### Independent scalar verification

`WitnessArithmetic.py` is a separate standard-library implementation using Python unlimited integers, not a wrapper over `QuotientCheck.inspect_receipt` and not a receipt parser presenting the existing Q as new evidence. `payload_values` performs fresh Python multiplication `D*Q`, checks both `det_B+D*Q=0` and the distinct relation with the other sign, and computes a secondary Euclidean `divmod(abs(det_B),D)`. `modular_ratio` calculates `det_B*D^(-1) mod p` in Python and reports the strict bound separately.

The `integer_receipt_scalars` boundary input check authenticates exact file bytes against a pinned SHA-256, parses its exact decimal scalars, and compares `det_core`, `det_B`, denominator bit lengths and residues. This is a bounded scalar-input interface, not a deterministic proof of matrix provenance. Native scalar arithmetic can choose just the needed raw decimal fields with its own order-aware reader; the complete input is not interpreted as a Lean kernel certificate.

### Complete primitive arithmetic and original sparse row relation

`primitive_payload` does not only inspect the denominator prefix. It consumes the whole `K28PRIMITIVE1` file:

1. exact dimensions/excluded index and denominator;
2. all 78,261 nonzero `c_j` records, exact canonical decimals, strict row indices, and association with original row labels;
3. the selected-row file `K28ROWS1 149155 92638 92638`, strict increasing original IDs and their agreement with the payload mapping;
4. exact coprimality `gcd(D,c_0,...)=1`;
5. all serialized Bezout support and the exact equation `u*D+sum(v_j*c_j)=1`;
6. with `--matrix` and `--row-ids`, explicit original sparse row lookup, and calculation at **each of 92,638 original columns** of `-D*A[4]+sum(c_j*A[original_id_j])=0`.

`ScalarReplay.py --full` enables all six tasks using explicit pinned inputs. This algorithm checks the already supplied primitive vector and source matrix directly; it does not regenerate its unit-reduction tape. Data from a coefficient record is used as a serialized integer, not located by list position alone. All untouched columns are checked, including columns not appearing in a participating sparse row, by testing the complete coefficient-vector array and verifying all original sparse column indices are present in the input.

## 2. Existing exact determinant input and previous root scalar check

The original integer determinant source evaluated the 15,746 by 15,746 sparse core using FLINT 3.6.0 `fmpz_mat_det_modular_given_divisor(det, A, d, 1)`, with eight FLINT threads, literal divisor, actual reconstructed core and explicit sign. That run's output receipt is an **input**, not an output of the added scalar program. Its status text is not a certificate.

Boundaries:

- This task does **not** redo the matrix determinant. It does not call the determinant algorithm under another filename.
- There is no fresh algorithmically independent full integer determinant result in this task.
- The root previously ran `.scratch/k28-flint-determinant.py` (SHA-256 `362f29d88ef8482c6cf6d5b8ce729c0b4041aa66d6831f10fc422cffdc36d340`). It parsed the original decimal receipt, used Python `divmod(abs(det_B),D)` and got `(1048576,0)`, checked `det_B=-det_core`, residues `280310566` and `719689441` modulo `1000000007`, and receipt SHA-256. **That is an exact decimal scalar check, not an independent determinant algorithm.**
- The current C program newly computes the quotient using a FLINT integer primitive and tests C `fmpz_mul/fmpz_add`; Python then redundantly computes the product/division independently. Neither claim is promoted into a determinant recomputation.
- The original modular producer used FLINT `nmod_mat_det` plus an explicit classical LU diagonal/permutation product, not two identical receipt copies. Here its completed receipt is compared with the exact decimal scalars modulo p. Its large matrix operations are **not** freshly rerun by `ScalarReplay.py`.
- If the full original `IntegerDeterminant.c` is rerun later with the same FLINT algorithm, label **exact rerun, not algorithmically independent**. It is a rerun of the same current-source FLINT determinant implementation; scalar agreement does not change that boundary.

## 3. Reproducible local inputs and external toolchain

All the following paths are repository-private evidence, required explicitly on the command line. Large original inputs and executables are intentionally not copied into this public source directory.

The repaired Windows discovery uses the **actually present** FLINT DLL:

- `.scratch/k28-index-determinant/toolchain/runtime/libflint.dll` and its companion DLLs, not the accidentally proposed nonexistent `libflint-28.dll`.
- The alternatives `--native-runtime` and `--native-dependency-runtime` must currently name that same actual directory. It is prepended to the native process's PATH so Windows resolves its companion `libwinpthread-1.dll`, `libgmp-10.dll`, `libmpfr-6.dll`, and `libopenblas.dll`. An arbitrary directory containing a few text files cannot be substituted for it.
- FLINT's narrower import libraries do not support this stage: it also uses integer multiplication/addition/comparison beyond the tested 19/20-symbol surface. Use explicit `.scratch/k28-exact-determinant/flint-3.6.0-all.lib` (`48689df43dd4c13b2f02c1ae19daecd6e9164621820b439325b1c6b9467d63f8`), never the nmod-only library for the scalar path. This is a statement about actual linked symbols, not a claim every FLINT API is certified.
- Native C checks Windows FLINT 3.6.0's ABI `sizeof(long)==4`, `sizeof(ulong)==sizeof(slong)==8`. Private headers come from `.scratch/k28-index-determinant/toolchain/flint-3.6.0/include`.
- Python is CPython via `.venv/Scripts/python.exe -B`; no added pip package is required. Clang is discovered on PATH, compiled with `-O2 -std=c11 -Wall -Wextra`, compiler-rt/lld and the explicit header/library path. The executable is built in a fresh named temporary directory, hashed in memory, run, and automatically cleaned up. Its **at-run** SHA is a reproducibility datum, not a guarantee that a future clang installation makes identical PE bytes.
- JSON output is a new file under `.scratch`, not one default location silently overwritten. All supplied input pins are checked before arithmetic runs.

## 4. Current replay template

Run from `D:\Spaces\Lean\Elkies28`. Replace the output path with a new private name when rerunning. Full inputs and tool paths are intentionally not implicit:

```powershell
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28GlobalIndex/ExactIntegerMinor/ScalarReplay.py `
  --scalar --full --sign `
  --receipt .scratch/k28-determinant-estimate/switch8-ready-20261212-045320-877/live8/core-determinant.receipt `
  --receipt-sha256 756a2ea017d7414b0221d52d84827cbd1fdd2b5c58a15bc0f309f5ed512fd42e `
  --primitive .scratch/k28-root-index-review/public-source-complete-20261211-183407-358/prepared/primitive.txt `
  --primitive-sha256 ecd6f8d14f82820e2311884c18c60ccb94e94620a05753ca36d3c193da45f3ab `
  --row-ids .scratch/k28-odd-primary-index/inputs/v2minor.ids `
  --rows-sha256 455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f `
  --matrix .scratch/k28-odd-primary-index/inputs/source.sparse `
  --matrix-sha256 64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45 `
  --old-modular-receipt .scratch/k28-index-determinant/real-20261211t2103/exact-mod-det.receipt `
  --modular-sha256 1e33ed64259529305f2a6049d39270ada7ef3c40d871984b5ee9ca846c859e27 `
  --independent-core-decimal .scratch/k28-flint-core-scalar.txt `
  --independent-core-sha256 57b391335b931b13b1b6115d874d8a4b0068e45f42638621bb8b5a0900360721 `
  --flint-include .scratch/k28-index-determinant/toolchain/flint-3.6.0/include `
  --flint-library .scratch/k28-exact-determinant/flint-3.6.0-all.lib `
  --native-runtime .scratch/k28-index-determinant/toolchain/runtime `
  --native-dependency-runtime .scratch/k28-index-determinant/toolchain/runtime `
  --output .scratch/k28-scalar-result-NEW.json
```

Useful smaller modes:

- `--sign` with pinned receipt/primitive/core input computes rationalized bits and modular residue facts from the exact integer payloads but no fresh scalar FLINT operation. To avoid relying on a receipt alone, use `--scalar` for the fresh primitive/core quotient stage.
- `--full` with the pinned original matrix and original row IDs exercises all serialized primitive coefficients and 92,638 columns, with no new determinant.
- `--old-modular-receipt` is optional: compare the old full modular computation, not claim to have rerun it. `--modular-sha256` is then required.
- Tests: `.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28GlobalIndex/ExactIntegerMinor/WitnessArithmeticTests.py`.
- Pure standard-library primitive-only API: `WitnessArithmetic.py --primitive ... --primitive-sha256 ... --row-ids ... --rows-sha256 ... --matrix ... --matrix-sha256 ...`. This bypasses native compilation, but cannot alone establish the scalar quotient unless its D is fed into the scalar stage.

`ScalarReplay.py` creates the output in exclusive/binary mode (the path must be new), writes one complete UTF-8 JSON document, flushes and fsyncs, then prints run status. It does not report success before the checks are finished or rename an older report as new evidence. If a stage fails, there is no successful report file at its intended new path. The actual process return code and nonempty native stderr are retained/checked rather than inferred from printed status markers.

## 5. Results and reproducibility facts

The finalized `--scalar --full --sign` invocation returned 0 at 2026-12-12T23:24:41.817797Z. Its JSON is `.scratch/k28-scalar-arithmetic-verified-20261213-v1.json`, SHA `c1732c9f4c30d1f1dc1d68af6944f8ecfc1acb803ebae0b87a37c48bf1865227`; native elapsed 0.050495500006945804 seconds, source `bdf8385450a4a49938e8674bb237b89b896091113883d0330472a2145a4c0f78`, stderr and compile stderr both empty, raw payload SHA `dbdee7e11897dba0df59d819221b3d5a6b8de0336ae9c02a5228d2dad4e6029c`. See `ArithmeticResults.md` for source/toolchain identities and unit-test record. These are new scalar arithmetic results, **not** a matrix determinant rerun.

As a separate observed check, the earlier primitive-only relation replay used SHA `ecd6f8d14f82820e2311884c18c60ccb94e94620a05753ca36d3c193da45f3ab` for the same original primitive text:

```
ARITHMETIC_ENGINE full_coefficient_gcd_and_Bezout_from_serialized_values anchored_fields_only=0
PRIMITIVE_COUNTS coefficients=78261 nonzero_bezout=1 d_bits=35579
D_DECIMAL_SHA256 5e4c9ac0b58a65e0c0b420c279f43a5d5689eabc382411dca4dd84ae62918a44
PRIMITIVE_GCD 1
BEZOUT_IDENTITY 1
ACTUAL_ROW_RELATION_RECOMPUTED 1 original_columns=92638
SOURCE_UNIT_TAPE_AND_SCALAR_DETERMINANT_RECOMPUTED 0
```

It supplied rows and sparse original matrix and returned exit 0. That was a separate observed primitive-only check, not proof that a combined scalar/full invocation succeeded.

## 6. Proof boundaries and no overclaim

### Checked externally by selected stages

- Exact identity `det_B+D*Q=0` and `Q=1048576`, from supplied `det_B` and `D`, with independently implemented FLINT and Python big-int arithmetic.
- `det_B=-det_core` using the supplied original `det_core` decimal, not using receipt `RELATION` as a substitute.
- At p=`1000000007`, resulting exact signed ratio is `-1048576`, residue `998951431`; the unscaled `det_B` residue is `719689441`, core `280310566`.
- Primitive denominator exact bit length `35579`, full gcd/primitivity/Bezout arithmetic, all original-row mapping and original-column relation.
- Raw input file hashes and, when `--scalar` is run, actual native process return code and runtime identities.

### **Not** run or inferred here

- No Lean kernel certificate, no `Nat.card` derivation, no ordinary class number, total group cardinality, isomorphism class or group structure.
- No second full integer determinant algorithm. Exact determinant source/provenance remains the earlier FLINT eight-thread computation.
- No replay of the 76892-pivot/1418963-row-addition unit-reduction tape by these scalar APIs. The root unit tape's scope is explicit in its own component.
- No fresh modular matrix determinant by this added scalar replay. The old modular comparison input has independent algorithms at its original producer but is used here as another supplied decimal comparison.
- No reconstruction of the sparse core, no rank conclusion based solely on a different scalar's nonzero value, no identification with integers `1048576` in unrelated computations.
- No premise that a hash makes data mathematically true. Hashes identify which data were used; stated identities establish relationships among the supplied exact numbers.

Two previously attempted in-process abbreviated one-thread determinant attempts were intentionally interrupted and were never success receipts. The completed eight-thread run is the external source cited above. Failed command logs while developing these checker files are not counted as successes; they demonstrate rejection behavior and have not been edited into positive outcomes.
