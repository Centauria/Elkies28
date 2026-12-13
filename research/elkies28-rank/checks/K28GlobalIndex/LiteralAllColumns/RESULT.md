# LiteralAllColumns — externally verified arithmetic, NOT final Lean closure

## What is actually certified

The committed `verify.py` has a fresh private output mode plus the entered
arithmetic subprocess; assertions are checked in the child (no `PYTHONOPTIMIZE`).
Current source parsing uses decimal `| page => value` and the correct 18-bit
row-id packing, not the unrelated old hexadecimal literal format.

All 78261 stored nonzero coefficients are checked against the selected-row
ids decoded from current committed Lean source. The coefficient slot is sparse
and not confused with an index in a dense nonzero array. Current `FullData.A`
signed incidence is decoded again through the current retained projections.
No `native_decide`, unsafe Lean evaluation, or unauthenticated type field
imports a statement from this external computation.

The successful independent arithmetic run gives:

- actual selected-row labels: `92638`, distinct and strictly increasing,
  physical source-row id `149154` last, excluded row id 4 absent;
- nonzero primitive coefficients: **78261**;
- signed retained events (also total widths of those participating selected
  projected rows): **1429881**;
- verified integer column equations: **all 92638**;
- primitive gcd: **1**;
- explicit integer Bezout identity: **1**, with **1** nonzero `v_j`;
- denominator decimal digits: **10711**;
- total coefficient decimal characters, including minus signs and the two stored
  zero fillers: **838322597**;
- exact signed identity: `c * selectedMatrix = d * FullData.A[4]`, subject to
  the explicit input boundary described in README.md, with the external
  primitive receipt providing the candidate values. This is not inferred from
  an old scalar receipt header or an approximate norm.

## Replay performed by root

First successes from the new committed verifier (including matching direct
literal decoding and coefficient labels), UTC
2026-12-13T19:27:17.615870+00:00 through 19:28:39.785185+00:00, RC0 in
`.scratch/k28-literal-all-columns-04/arithmetic.stdout.txt`, with empty stderr.
The final `...-06` receipt includes the decoded Lean version and repeats all arithmetic:
UTC 2026-12-13T19:39:06.163687+00:00 through 19:40:32.834332+00:00,
subprocess RC0, standard Python version 3.12 from uv and `direct-child PSAPI
peak RSS=6.03515625 MiB` (not a machine-wide measurement), stderr 0 bytes.
The receipt point includes exactly the same arithmetic totals. It does not
reuse PASS output without executing the whole relation again.

```text
uv run --frozen --no-sync python -B research/elkies28-rank/checks/K28GlobalIndex/LiteralAllColumns/verify.py --root . --primitive-bezout .scratch/k28-index-determinant/real-20261211t2103/primitive-bezout.txt --out .scratch/k28-literal-all-columns-06
```

The primitive candidate is read-only
`.scratch/k28-index-determinant/real-20261211t2103/primitive-bezout.txt`.
Its recorded direct hash is
`ecd6f8d14f82820e2311884c18c60ccb94e94620a05753ca36d3c193da45f3ab`, and it is
read by the explicit path and checked per current source slot here. Candidate
production was `.scratch/.../export_primitive.py` using the already real
committed `K28CRT/GlobalWitness.py`, with actual input hashes and commands in
`.scratch/k28-index-determinant/real-20261211t2103/commands.jsonl` (private,
never staged). The earlier dense sparse-elimination generation of w itself is
checked by the existing primitive-row replay. The same named input is used by the registered
`ExactIntegerMinor.replay.py --primitive-run row-relation` path, which is a
second implementation but does not by itself decode current Lean page syntax.
The current-source decoder here is therefore a complementary check.

Replay requires either that explicit private witness under this exact input
path or extraction of its separately authenticated archive, not an unbounded
search for any similarly named witness file. The full candidate text is not
stored as a git commit (hundreds of MB). The actual run has no hidden
resource: the driver records the exact absolute uv Python3 executable,
input paths, UTC, RC, stderr and measured child RSS. Failed attempts 01--04
remain private failures, especially incorrect denotation of the sparse
coefficient index and a memory reporter looking for `CompletedProcess.pid`;
04's actual arithmetic child passed but the wrapper itself failed. A wrapper
bug is not promoted to an arithmetic success. The final arithmetic and wrapper
run must both be zero and stderr empty.

## Exact limitations

- This does not yet create all local kernel-evaluation proofs in Lean, nor the
  numerical `Nat.card (V ⧸ R)` theorem or Smith normal form in Lean.
- It does not replace the exact modular or determinant computations. The latter
  must independently yield `|det(B)| < 2^21*d`, together with `det(B) != 0`.
  The older external exact receipt is not silently imported by these lines.
- It does not compute the **ordinary class number**, saturate the true unit
  group to obtain a regulator, or prove ordinary generation (`hpi`) or every
  relation (`hrows`). The real class-number and unit computations remain
  explicit NOT YET goals.
- For Lean support-count integration see **separately committed**
  `proof/K28ActualSupportCount.lean` and its own full successful public replay
  `.scratch/k28-support-count-bounded-06` at commit `3d1899d`. Neither this nor
  the present script recolours an unfinished proof-flow node.
