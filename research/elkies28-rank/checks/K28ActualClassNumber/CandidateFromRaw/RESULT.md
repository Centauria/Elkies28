# CandidateFromRaw: verified source and replay boundary

This is a **bounded, freshly verified candidate-production component**. It is
not an ordinary-class-number theorem, ordinary generation proof, or an
unconditional Lean global-index declaration. It does not run BNF/`bnfcertify`,
use GRH, or replace the integer kernel by a normalized field object.

## Actual source and mathematical object

The producer is [ProduceCandidates.gp](ProduceCandidates.gp), launched by the
standard-CPython-3.12 driver [replay.py](replay.py). It does **not** read an
existing aggregate/half candidate table during generation. It starts from the
explicit prepared literal weights, raw rows, raw CSR, and source-labelled roots,
with the required exact PARI/GP **2.18.1** executable. Proven integer
factorization and maximal-order certification are enabled.

For every selected row it verifies the actual `z = a + b*iso`, where
`iso = -(theta+k)/c1`, with **no extra division by `dn`**. It checks exact
`NN/dn` norm, every relevant maximal prime-ideal branch including `f >= 2`,
`q.e = q[3]`, `q.f = q[4]`, the source root labels, raw CSR valuations, and the
complete principal-ideal HNF. The only full table `G` is formed by scalar
updates from those fresh principal valuations, not by copying or comparing
against an old candidate table.

The completed full producer receipt is private:

- directory: `.scratch/k28-candidate-producer/20261212-110800-full03-final/`;
- driver/template: the public `replay.py` and `ProduceCandidates.gp`, whose
  template SHA-256 is
  `1397997252be7a4094266cb0769d1be1d8be915674d72f9d2d7e52b9c56f8fd7`;
- output: `.scratch/k28-candidate-producer/20261212-110800-full03-final/stdout.txt:93-98`;
- UTC: `2026-12-12T03:06:29.247402Z` to
  `2026-12-12T03:20:46.710761Z`; return code 0; empty stderr;
- `2026-12-12T03:20:46.710761Z` native completion, elapsed 857.469 seconds;
- **73924** literal rows processed in the original 149155-row namespace;
- **73927** nonzero candidate branch keys, each with twenty exact integers;
- **116357** accessed physical NP branches, degree counts `[80834,35523,0]`;
- **42430** computed physical-only zero branches, degree counts `[6907,35523,0]`.
  These are exported separately, not treated as omitted unexamined primes or
  fabricated nonzero candidate rows;
- no computed full vector cancelled to zero; every full integer is even and the
  emitted half table satisfies `full = 2*half` component by component.

The original producer completion predates direct-child resource accounting;
its peak memory was **not retained and is not invented here**. Earlier Map-copy
performance experiments were rejected and are not full-corpus receipts.

## Lead's independent acceptance replay

The lead ran the existing independent verifier,
[RealTwoTorsionIdeals/replay.py](../RealTwoTorsionIdeals/replay.py), against the
fresh tables. Its native command was exactly:

```
C:\Users\centa\AppData\Local\Temp\k28-native-pari2-88c4bcad346a\gp64-readline-2-18-1.exe -s 512000000 --default parisizemax=1200000000 D:\20261212-032657-630\input-script.gp
```

The verifier was supplied these actual inputs:

```
python -B research/elkies28-rank/checks/K28ActualClassNumber/RealTwoTorsionIdeals/replay.py --prepared .scratch/k28-real-ideal-public/public-final-20261212-021240-788/prepared --candidate-tables .scratch/k28-candidate-producer/20261212-110800-full03-final/candidate-tables --gp C:\Users\centa\AppData\Local\Temp\k28-native-pari2-88c4bcad346a\gp64-readline-2-18-1.exe --output-dir PRIVATE_NEW_OUTPUT
```

`PRIVATE_NEW_OUTPUT` is the only caller-chosen output placeholder; all other
paths are the actual recorded inputs and the exact GP executable path. For
this-machine replay, replace only that output path in the command shown above.
The malformed output-launch issue below is retained rather than hidden.

The initial launch omitted creation of its scratch parent and consequently used
a root-relative `/20261212-032657-630` output. It nevertheless ran the real GP
verifier, not a log reader. After the native output and counters had been
inspected, all outputs were preserved under
`.scratch/k28-root-candidate-verification/misplaced-root-20261212-032657-630/20261212-032657-630/`.
No such directory remains at the drive root. The corrected replay command in
the README must be used; the recorded snapshot is not treated as a fresh
authentication after its preservation move.

- Outer launch UTC: `2026-12-12T03:26:57.6335688Z` to
  `2026-12-12T03:29:57.3012752Z`, return code 0.
- Actual verifier UTC: `2026-12-12T03:27:01.407561Z` to
  `2026-12-12T03:29:55.314357Z`; native elapsed 173.922 seconds; return code 0;
  empty stderr.
- Direct GP-child peak working set: **1969385472 bytes**; peak private pagefile:
  **2961690624 bytes**. These are process values, not a host-wide maximum.
- The native stdout independently redoes every literal row's HNF/norm/complete
  branch valuation work, then matches every full and half vector: `73924` rows
  and `73927` branches. It does not rely on the generation terminal marker.
- The root selector classes are **not** identified. Large genuine `other_raw`
  coefficients are retained. `outside_f_GE2 = 0` is a checked count, not an
  assumption that residual-degree branches can be dropped.

## Independent table comparison

After reviewing [compare_existing.py](compare_existing.py), the lead ran it
against the earlier independently verified two-torsion input tables and all
twenty sparse-J outputs from the lead verifier. Private output:
`.scratch/k28-root-candidate-verification/semantic-diff-tables/comparison.json`.

The comparison checks every four-field record, each prime/GP-index key, source
label and twenty integer components; it does not compare just hashes or counts.
Result: every key set, full record and half record matched; all internal
`full = 2*half` and branch/source-label checks passed; **all twenty sparse-J
objects matched, with 1371501 nonzero components**. Return code 0. This is a
post-production exact comparison, not a substitute for the native arithmetic.
The first comparator attempt pointed at the input archive's outer directory
rather than its actual `tables/` subdirectory and failed before comparison;
that attempt is not counted as a match.

## Entry-point/resource tests on the reviewed source

The updated wrapper reads `GetProcessMemoryInfo` from the direct GP child,
including after normal exit. A dedicated non-arithmetic retained-handle test
passed, and an actual four-row literal smoke completed with return code 0 and
empty stderr in `.scratch/k28-root-candidate-production/smoke-20261212-033741-361/`.
Its UTC interval is `2026-12-12T03:37:41.480678Z` to
`2026-12-12T03:37:43.165623Z`; measured GP working-set peak is **443789312
bytes** and private-pagefile peak **1467830272 bytes**. This is a bounded
interface/resource test, explicitly `full_literal_production = false`; it is
not presented as another full production receipt. The complete producer run
described above used the same unchanged GP source, while the lead's independent
full verifier and table comparison are the independent acceptance runs.

All generated comparisons, logs and receipt JSON remain private. Only source
and human-readable documentation are committed. Any arbitrary table cache or
prepared directory must be freshly authenticated; a file name, success-looking
marker, hash, or return code alone is not a proof.

## NOT YET

- Exact `NumberField.classNumber K28Cubic.K = n` for a determined integer `n`.
- An unconditional numerical `Nat.card (V ⧸ R)` theorem or imported numerical
  odd-primary Smith data in Lean. The external matrix certificate remains
  separate; modular residues are not themselves integer determinant bounds.
- Instantiation of the genuine local-character/unit-cover bridge into a Lean
  two-torsion rank certificate for this exact family. Generic connector
  theorems and compiled root-residue/raw-element constructors are separate
  already checked components; this producer does not instantiate them.
- Full unit basis, exact unit index, saturation at every prime, true regulator,
  ordinary generation, `hrows`/`hpi`, or the final kernel equality.

In particular, the exact sparse ideals have genuine residual factors and must
not be silently equated with `ordinaryPrime(selector_t)`. The existing generic
`ClassTwoTorsionBridge` can use explicitly checked square ideals without that
restated selector equality, but its required character and unit-cover data must
still be combined and instantiated rather than assumed.
