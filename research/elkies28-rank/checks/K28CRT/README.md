# K28 read-only CRT audit

The supported checker is `VerifyCRT.py`. It uses only Python arbitrary-precision
integers, SHA256, deterministic primality testing and read-only file access for
receipt/CRT reconstruction; it does **not** import the campaign generators.
Its optional native commands are evidence gates, not implicit rebuild targets.

## Scope

Campaign: `/home/centauria/k28-index-compute/quotient-candidate-20261210c`.
A success receipt is **exactly** `lane-{0..7}/records/<7digit>.json`, with
canonical sorted JSON keys `config_sha256`, `det_mod_p`, `p`, compact separators
and a final newline. A legacy top-level `record.json` is rejected. The actual
plan contains **1,381** primes, not a guessed 1,390.

The current source identities (all rehashed from the actual files) include:

| input | SHA256 |
|---|---|
| config | `119c02f3574c78d1123454d6b6c46699cd525c535ff9a4028fc1313a2f6aa448` |
| original sparse A | `64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45` |
| selected B rows | `455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f` |
| restricted B tape | `08ab4f5c76620ae1e81b98d8183589cb4fefc785e39dad15f55e63812d36e56d` |
| full original-row tape | `3e74455a4149990d3ee4c5dcfb6d32f9e6f3d93c42ad251caa8d3cf5f56a8236` |
| row-4 primitive certificate | `83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2` |

No campaign, receipt, certificate, common generator or Lean source is edited.
No generated JSON or log file is produced; console output is status evidence,
not itself a certificate.

## What is actually checked

* Source, plan, lane and witness identities are SHA256-bound. The exact actual
  plan lanes are contiguous/disjoint with strictly decreasing, strictly bounded
  primes. Deterministic trial division verifies each prime independently.
* The affine direction is explicitly `d * ((det_mod_p * d^(-1)) mod p) ==
  det_mod_p (mod p)`, for **every** accepted receipt (both the modular residue
  identity and the inverse itself are explicitly tested). Any `p | d` is rejected;
  the completed candidate plan's exhaustive eligible-prime check found no such
  exclusion. Python big-integer accumulation avoids a 32/64-bit determinant,
  product or quotient overflow.
* CRT uses every available residue, verifies pairwise coprimality and rechecks
  every local residue. It declares a bounded centred quotient only when product
  `M > 2 floor(H/d)`. Partial receipt CRT is never promoted to a completed
  campaign result. Source identities are rechecked at the audit end.
* `--row-verifier` is an optional, previously built exact-GMP executable. It is
  passed the four direct raw inputs `A, selected_B_rows, FULL_OPS, CERT`. It is
  **not** invoked as PrivateDixon's nine-argument producer or its unrelated
  `--verify` CLI. Output dimensions, coefficients, denominator and return code
  are checked. The Python scanner itself does not claim this optional replay.
* The current `K28ROWORDER2 149155 92638 4 9954` relation has excluded-row
  coefficient `-d`. Reversing the source-bound decompressor reconstructs the
  selected-row coefficients; exact GMP sparse-column sums establish
  `d*A_4 = row_combination(B)`, use no second excluded row, and establish
  coefficient gcd 1. Here **row index 4**, not an alleged row 1381, is the
  extra row. Equivalently, `-d*A_4 + selected-row-combination = 0` is primitive;
  the reverse-signed verbal convention is not a different lattice relation.
  The selected-row Schur relation `(-d)*A_4 + row_combination(B) = 0`
  yields `(-d)*det(B)`, hence `d | det(B)` and `q = det(B)/d`, not `d*det(B)`.

`crt_minor.py collect`/`known_order` was read separately: its quotient uses
`H=floor(original_bound/d)` and modular division `det_mod_p*d^(-1)`. The plan
routine is named `get_plan`, not `validate`; its range/count/product checks
are independently repeated rather than trusted. The producer's engine replay
is another invocation of its own engine, not independent provenance.

## Commands

Portable Python entry (Linux/POSIX):

```sh
python -B research/elkies28-rank/checks/K28CRT/replay.py --selftest
# Receipt identities, source/witness identity and exact CRT; NO det replay.
python -B research/elkies28-rank/checks/K28CRT/replay.py --replay
# An explicit separately built row verifier is optional:
python -B research/elkies28-rank/checks/K28CRT/replay.py --replay \
  --row-verifier /path/to/verify-row-order
```

Native Windows Python reads `/home/...` through the configured UNC snapshot
(`K28CRT_PRIVATE_UNC`, default `\\wsl.localhost\Ubuntu`) without starting WSL.
Example:

```powershell
uv run --no-project --python 3.13 python \
  research/elkies28-rank/checks/K28CRT/VerifyCRT.py `
  --row-verifier C:\path\to\native-row-verify.exe
```

A separately reviewed **tested** integer determinant binary may be passed as
`--integer-engine`. `--replay-prime P` may be repeated; `--fast-engine` is an
optional distinct engine. `--wait-final --replay-all` requires every actual
planned receipt *and every fresh determinant replay*. The `--replay` wrapper
does not provide an implicit determinant engine: `replayed=0` is reported
honestly if no such replay happened.

## Explicit non-goals and limits

The independent all-integer `IndependentIntDet.cpp` experiments are **not an
accepted engine**. Review found wrong small-matrix results and modular-kernel
choices needing more work; no tested full-campaign replay was obtained. They
are deliberately not used or built by `replay.py`, not counted as successful
verification, and must not be cited for residue correctness. Root's external
Linux GMP/out-of-scope scalar replay is reported by root separately, not as
this Python program's own replay.

A successful source-locked CRT supplies the bounded selected-minor quotient.
A selected-minor quotient alone is only an **upper** bound on the global row
lattice index, not a saturation equality: adding an additional original relation
can remove a nonunit rational-coordinate factor. The tested primitive row-4
relation is equally important in the **opposite** inclusion direction. If the
independent all-prime determinant replay establishes `q = det(B)/d = -2**20`,
then the full-A index is a divisor of `2**20`. Together with the independent
mod-4 input and exact mod-2 right-kernel rank, the generic Lean theorems force
the opposite divisibility and the elementary equivalence. No comparison of
several extra-row denominators is needed. This is a minor/lattice relation,
not a claim that B saturates the full relation lattice or that q itself is a
primitive denominator. The receipt/CRT program does not trust replay counts;
`VerifyFlintCRT.py` additionally re-checks actual per-prime FLINT stdout,
nonzero exits, source SHA identities and every determinant residue.

The current measured numbers and their precise status are in `RESULT.md`;
these external certificates still need to be represented by Lean forms or
bounded verifiers, and this audit alone does not prove the Lean theorem.
