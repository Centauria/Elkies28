# Two-modulus bounded exact quotient review

**External arithmetic completion, not a Lean `q`/class-number theorem.** It
checks two real receipts and recomputes exactly
\[
Q=|\det(B)|/d \equiv (-r_p) \pmod p,\quad p=1000000007,1000000009,
\]
from **signed** det(B) residues. Neither integer det(B) nor its quotient
residue is asserted big-integer data. No large rational CRT determinant is
computed. The trivial divisibility calculation `2^20 | Q` is exact.

For the actual two principal receipts in the separate private provenance:
`[719689441, 583965745]`, `d mod p=[749471937, 838600563]`, giving
`detB/d mod p=[998951431, 998951433]`; exact signed CRT = **-1,048,576**,
hence positive `Q=1048576=2^20` **inside the separately verified open
interval**. The script never supplies that candidate to any determinant
producer. If no executable is requested, parsed receipt arithmetic isn't new
native execution and here don't claim it to be.

## Input and mathematical premise boundary

- both complete `K28_SELECTED_MODDET1` 16-line receipts, **not** just solved
  modular quotient residues. Fixed field order plus nonzero full-rank
  dimensions `15746`, `11987260 nnz`, FLINT 3.6.0 and native determinant vs
  separately executed classical LU/permutation parity agreement is checked;
  `det(B)=-det(C)` prevents sign ambiguity with the actual labels;
- the full 92638-index `K28PRIMITIVE1` file. A coefficient line's slot is
  its **selected-square row slot**, not original raw `A` label and not a core
  or `all 92638 nonzero` index. Actual complete `K28ROWS1` is required for
  default label checking and strictly increasing `slot`s demand bounds/injective.
- integral Bezout recomputes `u*d+sum(v_j*c_j)=1` on given file; gcd is
  recomputed on all coefficient values (without dropping zero positions),
  not trusted based on primitive 'producer'. Both d inverses checked by Python.
- For real `--verify-current-literal`, this imported and invokes
  `LiteralAllColumns.verify.arithmetic(ROOT, primitive)` whose all-column,
  92638-column packed **current FullData** replay check is source-ID complete.
  No guessed core decoder and no `row ids subset` inference. In that mode
  the row IDs decoded by the current verifier are used to recheck raw labels
  before crt; user-supplied `K28ROWS1` is deliberately not needed / mixed.

The `--strict-quotient-bound 2097152` and
`--q-is-integer-from-external-quotient-theorem` flags are **assertions about
external premises**, not results of modular arithmetic or numerical
approximations. The integer positivity premise is the augmented-index
interpretation of the primitive relation, with `L_Z` row lattice and
`L'=L_Z+ℤ A[4]`, for nonsingular B. `0<|det B| < d·2^21` is NOT obtained from
our CRT. The independent checked directed numerical-product final **BigInt**
comparison is documented in
[`K28TightBound/README.md`](../K28TightBound/README.md) and established
by running that actual independent verifier; loose numerator/denominator
source interval claims alone would not suffice. See
[`../RESULT.md`](../RESULT.md) for the binary quotient, chosen minor,
full all-column primitive check and `L_Z'⊆R⊆V` index hypothesis.

The bounded modular computation's contribution is **Q=2^20 under those
external inputs**. The additionally known binary surjection and inclusion imply
`2^20 | [V:R] | Q`; this forces external genuine presentation index `2^20`.
CRT alone proves no (original full) V/R order, no ideal norm/generalion, h etc,
and merely gcd-relation alone would prove only upper divisibility, not that
lower `2^20` or full finite rank/tight bound. No `Lean_Nat_card` or ordinary
ideal class generator or ordinary field class number is bundled here.

## Deterministically reproduce scalar replay

From repository root, prefer the existing virtualenv `.\.venv\Scripts\python.exe`
(or `.venv/bin/python`, Linux) — no project package installation, nor need
`--no-project` ephemeral env. Plain Python standard library suffices. Replace
the **paths to actual caller inputs**, there is no private default/binary.

```text
& .\.venv\Scripts\python.exe -B research/elkies28-rank/checks/K28GlobalIndex/BoundedCRT/bounded_crt.py `
  --receipt-first ACTUAL/receipt-p1000000007.txt `
  --receipt-second ACTUAL/receipt-p1000000009.txt `
  --primitive ACTUAL/primitive-bezout.txt `
  --row-ids ACTUAL/v2minor.ids `
  --strict-quotient-bound 2097152 `
  --q-is-integer-from-external-quotient-theorem `
  --private-output FRESH/crt-scan-result
```

`--private-output` is optional; if present it must be new and is the ONLY new
artifact (`result.json`). Otherwise the JSON is printed on stdout. **Hashing
cache input is reproducibility bookkeeping, not a logical or Lean proof.**
To use the current all-column packed source as the mouth source of row labels:

```text
.\.venv\Scripts\python.exe -B research/elkies28-rank/checks/K28GlobalIndex/BoundedCRT/bounded_crt.py `
 --receipt-first RECEIPT_1000000007 --receipt-second RECEIPT_1000000009 `
 --primitive PRIMITIVE --root REPOSITORY_ROOT --verify-current-literal `
 --strict-quotient-bound 2097152 --q-is-integer-from-external-quotient-theorem
```

That adds the literal source round (approximately 91s on a prior run);
cached mode does not replay relation all columns. Neither mode creates
`Manifest.toml`, build cache, numerator big determinant files or hidden
private `modulocore`.

## Fresh native receipt production

`bounded_crt.py --fresh-native` compiles the existing **public** native source
`../ExactMinor/flint_mod_det.cpp`, checks the FLINT 3.6 ABI compile static asserts,
and runs it by the original `ExactMinor` invoke() bounded child wrapper, using
actual core/local column labels/strict internal sign records in explicit CLI
paths. Do not simply call a different core/det program and rename outputs.

Should have new filenames for BOTH receipts; `--fresh-native` fails if either
already exists. The explicit successful command can instead be split into two
fresh calls through the existing producer, yet the bounded functor module
can manage them together:

```text
.\.venv\Scripts\python.exe -B research/elkies28-rank/checks/K28GlobalIndex/BoundedCRT/bounded_crt.py `
 --fresh-native --produce-prime 1000000007 1000000009 --threads 1 `
 --core ACTUAL/selected.core.sparse --core-map ACTUAL/selected.core.map `
 --core-index ACTUAL/selected.core.index `
 --runtime FLINT/dll-directory `
 --flint-include FLINT/3.6.0/include --flint-library FLINT/flint.lib `
 --receipt-first FRESH/p1.txt --receipt-second FRESH/p2.txt `
 --primitive ACTUAL/primitive --row-ids ACTUAL/v2minor.ids `
 --strict-quotient-bound 2097152 --q-is-integer-from-external-quotient-theorem
```

Compiled EXE, command logs and `--private-output/result.json` are artifacts only.
The compile uses LLVM `clang++ -O2 -std=c++17 -rtlib=compiler-rt`, actual
FLINT import lib and headers. Neither paths to any private `.exe` nor import
lib hardcoded by default are accepted. Source `flint_mod_det.cpp` computes
both `nmod_mat_det` and `nmod_mat_lu_classical` and reads core.csr **local
dense columns**, NOT the homological `columns[c]` mapped original IDs. It
varifies permutations and raw row labels and det sign. Core CSR source is
imported through CLI — not Lean serial/raw notation and not a WSL client
instruction.

## Shell dispatch

`.\.venv\Scripts\python.exe` stdout/stderr redirect into **new** files if logs
desired; no `log/manifest` is committed by this folder. `bash replay.sh`
requires explicit root,two receipt-dll raw paths,primitive,output first:
default Python prefers repo `.venv`, passes an optional `--python INTERPRETER`
before any remaining verifier flags (not native exe). Use the long command
above if bash parsing/array quoting is not reliable on host. It requires
`--row-ids` or `--verify-current-literal`, rejects insufficient argument
count, expects strict bound `2097152` plus explicit external integer quotient
premise. It never sets thread environment variable beyond parent; if using
native code, the checked per-process `FLINT_NUM_THREADS` set by invoke() matches
receipt (one or two; all floating bound checks need separately using correct
threading already not part of CRT).

## Negative tests

`.scratch` selftest rejects residue-out-of-range, non-invertible d (when p holds),
det(C)=0, mismatched LUP product; with actual input field full numerators it
tracks negative detB and rejects Q=0 or `Q>=bound`. It checks raw input not
merely success file exists (more test output in the leaf private report);
small synthetic CRT cases are not mistaken for k28 data. The ordinary
two-primary unequal full smith factors aren't derived from quotient-only.
