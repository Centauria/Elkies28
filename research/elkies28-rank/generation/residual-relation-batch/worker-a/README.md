# Worker A: bounded residual-relation exact-data pilot

## Result

**16 / 16 assigned selected residual positions `k = 1, ..., 16` passed the exact external data checks.** No candidate was rejected. This is an exact arithmetic/data result, **not** a claim that 16 new localized row relations have been compiled as Lean theorems.

The accepted rows use actual `KrylovData.residualRow` indices, actual `FullData.rowCode` sign-decoded CSR entries, actual nonzero producer metadata, exact rational norm factorization, actual `keep`/`invCode` and `Datum` evidence, and explicit SmallNine support. For every accepted record:

- `remainingCofactor = 1`, `factorizationComplete = true`, and `obstacles = []`;
- the signed norm is exactly reconstructed by its sign and checked prime-power product;
- each decoded coefficient agrees with the exact selected-prime norm valuation;
- deleted nonzero coordinates = 0 and unaccounted nonzero entries = 0;
- an independent integer/artifact recheck of the emitted record passed.

The full 64-inspection bounded record, including all prime-power factors, signed norms, raw entries, roots, leaves, literal input lines, semantic provenance, and per-input SHA-256 hashes, is [pilot.json](pilot.json). The report there explicitly reserves `sourceRow` for a matrix row, `residualTableIndex` for `j`, and `certifiedResidualPosition` for `83418+j`; selected `k` counts genuine source `< 133640` positions with nonempty raw CSR. No scalar was accepted as an extra relation.

## Exact accepted batch

`raw = selected + SmallNine` counts actual nonzero signed raw CSR entries. Factor count includes the complete rational absolute-norm factorization, including C1 and other small factors, not just selected primes.

| selected k | residual j | certified residual position | source row | raw | signed norm | rational factors | exact recheck |
|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 1 | 83419 | 31408 | 21 = 11 + 10 | −1 | 19 | pass |
| 2 | 3 | 83421 | 89675 | 21 = 13 + 8 | +1 | 21 | pass |
| 3 | 4 | 83422 | 18180 | 23 = 14 + 9 | +1 | 22 | pass |
| 4 | 5 | 83423 | 102499 | 21 = 11 + 10 | −1 | 19 | pass |
| 5 | 6 | 83424 | 130544 | 21 = 12 + 9 | −1 | 20 | pass |
| 6 | 7 | 83425 | 84277 | 23 = 13 + 10 | +1 | 21 | pass |
| 7 | 8 | 83426 | 39347 | 19 = 11 + 8 | +1 | 19 | pass |
| 8 | 9 | 83427 | 77133 | 20 = 10 + 10 | +1 | 18 | pass |
| 9 | 10 | 83428 | 112058 | 21 = 12 + 9 | −1 | 20 | pass |
| 10 | 11 | 83429 | 54560 | 20 = 11 + 9 | +1 | 19 | pass |
| 11 | 12 | 83430 | 54935 | 20 = 11 + 9 | +1 | 19 | pass |
| 12 | 13 | 83431 | 122736 | 20 = 12 + 8 | +1 | 20 | pass |
| 13 | 15 | 83433 | 22950 | 21 = 12 + 9 | −1 | 20 | pass |
| 14 | 16 | 83434 | 11394 | 22 = 13 + 9 | −1 | 20 | pass |
| 15 | 18 | 83436 | 109300 | 23 = 14 + 9 | −1 | 21 | pass |
| 16 | 19 | 83437 | 100165 | 21 = 12 + 9 | −1 | 20 | pass |

## Literal index-map verification and briefing mismatch

The first 32 entries decoded directly from the actual residual table exactly equal the existing [probe.stdout.log](../residual-row-probe/probe.stdout.log), and the probe's first four source-only non-scalar indices `[0,1,3,4]` also match. The residual table's SHA-256 is `840d0e15792c7712d107d155bc2cb5e4e8c3efbc44f0279ccc26533a1d89c932`.

All first 64 non-scalar decoded CSR rows inspected are nonempty; consequently the source-only non-scalar ordinal and the nonempty-CSR selected `k` agree on this bounded prefix. The k0 anchor is correctly `(j=0, source=34672)` and was not recomputed because it is already certified.

The originally quoted briefing anchors `(k1=34772, k2=44860, k3=46162)` **do not match this literal table's selected map**, which instead gives `(k1=31408, k2=89675, k3=18180)` at residual indices `(j1,j3,j4)=(1,3,4)`. Actual literal `j31=70298`, and selected `k32=125816` at `j37`; the quoted `32=91718` is not used to override the table. These quoted anchors are retained only as comparison observations in the JSON, never substituted as hidden data. The task owner subsequently independently read the same first-32 probe sequence and `[0,1,3,4]`, and confirmed that the earlier briefing's `34772/44860/91718` sequence was wrong. There is no alternate intended map: the literal decoded table is authoritative, with no arbitrary index replacement.

## Checks actually performed

[pilot.py](pilot.py) imports the existing row-cert-data generator rather than duplicating its table, norm, producer, and leaf parsing. The replay then does all of the following exactly:

1. Decodes targeted packed residual, CSR, `invCode`, and `keep` slots using their literal bit widths and keeps the actual raw coordinate, signed field, and coefficient.
2. Reads only target source rows of `RelationInput.txt`, target columns of `Columns.txt`, and the actual raw-data/Datum leaves at decoded support coordinates. `keep(invCode(raw)) = raw` is checked for every retained raw coordinate; the 92638 deleted sentinel is handled as `None`, not an ordinary coordinate.
3. Recomputes `s = a*C1 - b*K` and the signed cubic norm from exact integers. Absolute ideal-norm target is `|linearNorm|`. Division is only by rational primes actually present in decoded support, with each exact multiplicity `e`, nondivisibility by `p^(e+1)`, exact signed product reconstruction, and independent deterministic trial-division primality. No general factorization is used.
4. Checks `b % p != 0` and `C1 % p != 0`, raw root `a + b*rawRoot ≡ 0 mod p`, translated root `-C1*rawRoot-K-translatedRoot ≡ 0 mod p`, and the translated monic cubic root congruence. The decoded coefficient must equal the norm-derived valuation.
5. Classifies every raw entry as selected kept/Datum-backed support or explicit SmallNine bad support. Every rational factor is classified selected, C1, or permitted other-small. Deleted and otherwise unaccounted entries are errors, not silently discarded support.
6. Recomputes integer identities and artifact references from the emitted records without calling the frozen record builder, and asserts the residual occurrence position relation.

No positivity argument is used to claim a missing factor does not exist. A failed check would instead be reported per candidate. Here the bounded failure lists are empty. The existing k0 standard-axioms replay is checked only as a prior receipt; no new Lean or GP process was launched.

## Reproduction and bounds

From `D:\Spaces\Lean\Elkies28-line1`, run:

```powershell
& 'C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe' -B research/elkies28-rank/generation/residual-relation-batch/worker-a/pilot.py
```

Expected exit status is 0, and the script rewrites [pilot.json](pilot.json) deterministically except for the resource timings. The captured final console output is [run3.stdout.json](run3.stdout.json), with [run3.result.txt](run3.result.txt) containing `WORKER_A_PILOT_RC=0`.

The replay decodes all 9,200 short residual labels but **at most 64 non-scalar CSR rows**, skips 11 scalar-table positions within that prefix, and materializes arithmetic only for the assigned 16 rows. There is no full 92,945-column scan, no materialized full raw-relation matrix, no GF(2) recomputation, no class-group/BNF/Fourier work, and no build.

The final run used one normal Python process for **0.421875 seconds Python CPU time / 0.4191613 seconds wall time**. Three sequential repair/replay attempts used **1.203125 seconds total Python CPU time**, well beneath the five-minute budget. Internal guards are 280 CPU seconds and 300 wall seconds. `peakWorkingSetBytes: null` records an unavailable Windows API measurement, not zero memory.

The first attempt failed with a caller-list nesting `TypeError`; [run.stdout.json](run.stdout.json) and [run.result.txt](run.result.txt) preserve that receipt. It was a tooling bug, not a mathematical failure. The corrected [pilot.py](pilot.py) also passed run2; the final run3 adds the exact `PackedCSR`, `FlatLead.slot`, and `certifiedRow` files to its hashed semantic sources.

## Provenance and scope

All literal source SHA-256 hashes, including the replay script, frozen generator, every selected Datum definition and each actually selected raw-data leaf, are recorded under `inputSha256` near the end of [pilot.json](pilot.json). Important inputs include `proof/KrylovData/Tables/ResidualRow.lean`, `proof/FullData/{Payload,Projection,Matrix}.lean`, `proof/{PackedCSR,FlatLead,K28CertifiedRowKernel,K28Cubic,K28LinearFactorNorm}.lean`, `research/elkies28-rank/data/{RelationInput,Columns}.txt`, and the actually selected `proof/raw/` and `proof/roots/` files. Artifact replay hashes are in [SHA256SUMS.txt](SHA256SUMS.txt).

These new records are **discovered exact arithmetic only**. A later Lean proof must still instantiate the relevant certified residual semantics. No ordinary integral-row theorem, `hgen`/`ordinaryPiModTwo` surjectivity, or mod-two generation result is claimed; genuine ordinary mod-two generation remains an explicit separate gap. Only `research/elkies28-rank/generation/residual-relation-batch/worker-a/` was created/modified by this worker. Nothing was committed.
