# Global CRT receipt replay (native Windows)

**Scope.** This is a bounded receipt/reproducer candidate, not a completed Lean
proof and not a new determinant campaign. It supports the explicit old signed
`A`, row-selection IDs, exact sparse core, selected-minor operation tape and
**separate full-row** operation tape belonging to the historical v2 plan. It
does not change any other checker or start/stop running jobs. All generated
files belong outside the repository.

The bound coming from the minor is an inequality. The certified geometry is
`d*A_4 = sum(beta_j B_j)` (primitive, row index 4, `d>0`), so the full-A index
divides `det(B)/d` and is no larger than its absolute value. It does **not**
say that `det(B)=d`, that B is saturated, or that the full order is 1390. The
exact sparse core is `15746 x 15746`; the modular engine's residual dimension
is `9954`: do not interchange these quantities.

## No WSL execution

Use native Windows CPython, not `wsl.exe`, `bash` or a Linux ELF verifier. A
`/home/...` string in a legacy `config.json` is a **read-only data path**, which
this Python driver maps to the UNC snapshot (or another explicit prefix from
`K28CRT_PRIVATE_UNC`). It never becomes a shell command. This distinction also
leaves historical Linux receipts independently readable on Windows.

A native row verifier, built by `BuildNativeGmp.py`, takes exactly four paths:
`source.sparse`, `v2minor.ids`, full `inact64.ops`, and the full-path
`dixon-extra4-full.cert`. It does not take the restricted minor tape as a
substitute for global hints. Its successful output is
`EXACT_ORIGINAL_ROW_ORDER row=4 ...`. The legacy six-argument `--verify`
PrivateDixon wrapper in the two published historical producers has a different
CLI; the driver deliberately does not mix them.

## Commands

From this directory (`--build-row-verifier` is optional if a tested native
checker already exists, and writes only to an external private directory):

```powershell
python -B GlobalCertificate.py --selftest
python -B GlobalReplay.py receipts --existing C:\private\full-campaign `
  --build-row-verifier C:\private\native-gmp `
  --gmp-dll C:\explicit\libgmp-10.dll
python -B GlobalReplay.py receipts --existing C:\private\full-campaign `
  --row-verifier C:\private\native-gmp\native-row-verify.exe
```

`receipts` requires all **1381** canonical receipts with the original config
identity, and their exact CRT, even when given a native row verifier. If only
72 exists, it returns nonzero and no integer quotient. With all 1381 but
without the independent replay directory, it still reports a read-only receipts
audit only (`independent_1381_determinants_verified=false`). No quotient in a
partial accumulator is promoted into an integer.

To make a complete bounded composite (only after third-party replay has really
completed its 1381 individual residues and source comparison), use:

```powershell
python -B GlobalReplay.py verify --existing C:\private\full-campaign `
  --row-verifier C:\private\native-gmp\native-row-verify.exe `
  --source C:\private\old-inputs --flint C:\explicit\completed-independent-replay
```

Only this path prints `GLOBAL_INDEX_DIVIDES_TWO_POW20`. For the actual historical
run named `k28-flint-independent-run-20261210ThyO8`, it invokes the existing
`VerifyFlintQuiescent.py --crt-only` gate. That gate retains the original
`flint_lu.cpp` SHA-256
`8353d6363562441acd6d6f5e6b9dbee044f8c67efc6ebc3d3e3d2071efd3c85c` and frozen
runtime-binary pins. Do **not** silently substitute the newer different FLINT
build/source accepted by `FlintReplay.py`. Its `--verify-foreign --p` option
remains a separate partial audit outside this composite driver. The native
historical gate checks every actual exporter/LU log and matches each det(B) mod
p to an original full-plan receipt; it reads, never modifies, the run.

At native observations on 2026-12-10, this run had 573, later 579, then
613/1381 records while all valid observations were accepted (and continued
producing new records). Consequently this integration
was tested only to its correct incomplete rejection; **no complete composite,
all-1381 third-party replay, or success banner was observed in this task**. No
race reading is treated as evidence. The short observation (`--settle=1`,
`--timeout=12`) is a deliberate no-wait/no-job-management setting; expanding it
cannot convert missing third-party records to completed records. Even a full
composite would not be a Lean theorem that the characteristic 28 order equals
2^20; it needs the separate verified modulo-4/signature bridge.

Freeze and authenticate the raw inputs, then actually recompute the bound with
the public bound algorithm rather than trusting a unit/**odd** bound:

```powershell
python -B GlobalReplay.py create --out C:\private\prepared-v2-replay `
  --source C:\private\old-inputs `
  --matrix C:\private\source.sparse `
  --row-cert C:\private\dixon-extra4-full.cert
```

`create` is **only** source freezing and bound recomputation. It neither
regenerates tapes/IDs nor launches a producer. The call above accepts the exact
old SHA-256 identities including `A=64b1...6d45`, rows `455f...f43f`,
restricted ops `08ab...6d56d`, full ops `3e74...8236`, certificate
`8372...ec2`, core `c323...4910`; a pin named `v2minor.bound.hex` must be
recomputed, not supplied ad hoc. The private `BOUND_RECOMPUTED.txt` and
`INPUT_IDENTITIES.txt` retained by `create` are private output, not tracked
JSON/artifacts. On the tested actual run, the bound prints
`best=scaled_rows index_bound_bits=63165 odd_index_bound_bits=63145
v2_at_least=20` and `bound_sha=5687...ac3`.

The output file is literally `v2minor.bound.hex` (two lines), while the old
campaign also calls its alias `v2minor-bound.hex`; both have the same bytes.
Its first integer is **unscaled** into an unnormalised `index_bound`. Neither
that integer nor `odd_index_bound=index_bound>>20` is an integer determinant.
The CRT planner's upper bound is `floor(index_bound / verified_d)`. This
explains why `campaign-v2-row4-v1` and `quotient-candidate-20261210c` have
`1381` primes despite the minor's modular residual dimension being `9954`.

## Producer source candidate (legacy POSIX)

The exact previously reviewed `.lake/lead-crt-review` source bodies are copied
into public `crt_minor.py` and `crt_campaign.py`; the new module docstrings only
spell out their wrapper/native-verifier distinction. Their original SHA-256
checksums are
`3b90029983e7e3352acb75c58accf47a96f4c9bde03187a6d13179adc8e7cab2` and
`3b2aea4d63e17e13735282c062a7f1239c898378a233bcb948edea1d06b8236e`.
These files use `fcntl`, Linux resource limits and the already built binary64
OpenBLAS exact modular engine. They cannot be silently run as native Windows
workers, and this driver will not route them through WSL. A new native worker
would need separately reviewed binary runtime dependencies and an explicit
operator launch.

For a source-level historical production recipe, `GlobalReplay.py
production-plan` prints the stages and exits without doing them. After running
`create` in a POSIX environment under an **explicit (future) operator decision**,
the producer's essential initialisation is:

```text
python3 crt_minor.py init WORKDIR SOURCE_A SOURCES/v2minor.bound.hex EXACT_BLOCKED_DET \
  --rows SOURCES/v2minor.ids --ops SOURCES/v2minor-inact.ops \
  --panel 128 --slab 112 --identity-file EXACT_BLOCKED_DET.cpp
# The legacy PrivateDixon wrapper --verify is what this particular
# planner expects. It is NOT NativeRowVerifier.cpp with four raw inputs.
python3 crt_campaign.py plan WORKDIR \
  --row-order SOURCES/dixon-extra4-full.cert SOURCES/inact64.ops LEGACY_WRAPPER --lanes 8
python3 crt_campaign.py run WORKDIR --limit N
python3 crt_campaign.py status WORKDIR
```

For a current full-plain replay substitute the verified native four-input GMP
relation checker before numerical promotion; do not invoke the incompatible old
planner wrapper in the mistaken hope it establishes the new row relation.
Additional historical command flags (`--timeout=90`, single OpenBLAS thread,
user-sanctioned code license/binary identities) belong in the operator's full
production note. These routes are not all-code execution paths from this
Windows driver. **No fresh full 1381-prime replay was run by this task.**

## Tested evidence (native Windows CPython, no WSL processes)

1. `GlobalCertificate.py --selftest`: correct signed q CRT and bound algorithm
   hook, inverse direction, centred-range rejection and partial-count policy.
2. Private `create`: all raw hashes copied with reread checks, and exact
   `v2minor.bound.hex` was regenerated. The bound identity matches SHA-256
   `5687a49118eb64c27b96dc851a438a18a1590e8ac537bae884fc79910c106ac3`.
3. `campaign-v2-row4-v1`: `RECEIPT_COUNTS verified=72 expected=1381` and exit
   1; no quotient or global banner. Its cfg is `5f20...a4`; it is not silently
   replaced by another campaign's records.
4. `quotient-candidate-20261210c` (cfg `119c...448`): all 1381 historical
   receipts independently *parsed and recombined*, with native GMP row relation.
   Reconstructed `q=-0x100000`; `READ_ONLY_RECEIPT_AUDIT_OK`. The independent
   **log/execution** gate was invoked, observed only 573 valid records within
   12 seconds (579 soon afterwards, then 613 during final review), and rejected
   the incomplete third-party run. Its execution is expressly not certified as
   all completed in this task; enrichment from more old primary receipts cannot
   establish third-party independence.
   The native checker from `%TEMP%\k28-gmp-native\native-row-verify.exe`
   returned `row=4 denominator_bits=35579 original_columns=92638
   residual_coefficients=9954` with the full original tape.

Do not use the known-bad `IndependentIntDet.cpp` small-matrix scenario as a
determinant checker. `ExactBlockedDet.cpp` is its production source candidate
(original current SHA `0b18...bc9`), not an independent arithmetic proof. The
external `native-row-verify.exe` and its GMP DLL must still be distributed as
an operator-authorized per-machine binary receipt; none of these private
binaries is embedded in this public source change.
