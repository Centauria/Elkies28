# RESULT — bounded actual primitive relation modulo 1000000007

**Status: PARTIAL bounded component, not closure of the ordinary class-number /
global-index node.** This component supplies actual signed-matrix arithmetic and
an independently replayed small Lean relation. It does not supply an integer
minor, global index, complete odd-primary presentation or ordinary class number.

## Actual data and public declarations

The actual source is `proof/FullData/Matrix.lean`, not a historical CSR file.
The selected rows are the existing `K28SelectedRowLiteralData` rows. The
primitive input is the existing `.scratch` file identified below by SHA-256;
its filename or historical origin is not used as a substitute for checking it.

`proof/K28PrimitiveModularSupport.lean` defines `ModTerm`, `termOK`, `value`,
`blockOK`, and proves:

```text
bounded_modular_relation
  (h : blockOK q column ts denominator = true) :
  (ts.map (fun t => q t.slot * (actualA t.slot column : ZMod p))).sum =
    denominator * (actualA 92638 column : ZMod p)
```

The checker validates every direct packed position, selected slot, retained raw
column, sign-coded field and nonzero coefficient. The conclusion deliberately
remains a bounded sparse sum until a separate complete-support theorem is
proved.

`proof/K28PrimitiveModP1000000007.lean` contains all 92638 primitive
coefficients modulo 1000000007, packed two 30-bit entries per 60-bit word in a
balanced lookup tree. Its public definitions are `modulus`, `coefficientNat`,
`coefficient`, `denominator`, `pilotColumn`, and `pilotTerms`. The kernel proves
only the 30-bit extraction bound `coefficientNat_lt_two_pow_thirty`; the external
verifier separately checks the stronger canonical bound `< modulus` for every
coefficient. `modulus_prime` proves `Nat.Prime 1000000007`.

The selected minimum nonzero-support pilot has:

```text
column = 7762
slot = 46509, raw position = 13, field = 2, coefficient = 244575205
slot = 78428, raw position = 0,  field = 2, coefficient = 755424802
```

Field `2` is signed integer `1`. The coefficients sum to `1000000007`, so their
sum is zero modulo the prime; this particular excluded-row right-hand side is
zero. The two coefficients and two signed entries are all nonzero. The actual
checked declarations are `pilot_checked`, `pilot_modular_relation`, and
`pilot_card : pilotTerms.length = 2`.

The independent Python verifier recomputes all 92638 equations
`q * selectedMatrix = denominator * FullData.A[4]` modulo 1000000007, with
1429881 nonzero modular incidences. It also proves externally that the two pilot
terms are the complete nonzero modular support of column 7762, and rechecks the
integer Bézout identity and primitive gcd. Those external facts are not promoted
to a Lean integer relation or full-support theorem.

## Independent source generation

Final candidate generation used native unoptimized Python 3.12.14:

```text
.venv\Scripts\python.exe research/elkies28-rank/checks/K28GlobalIndex/PrimitiveModular/generate.py `
  --primitive .scratch/k28-index-determinant/real-20261211t2103/primitive-bezout.txt `
  --output proof/K28PrimitiveModP1000000007.lean `
  --private-out .scratch/k28-primitive-modular-generate-06/candidate
```

Arithmetic candidate time: `2026-12-14T03:30:35.786307Z` to
`2026-12-14T03:31:04.638251Z`, RC 0. A later proof-bound fix was synchronized
in the generator. A fresh private regeneration then used output
`.scratch/k28-primitive-modular-regenerate-07/generated.lean`, from
`03:41:06.2682625Z` to `03:41:35.6331545Z`, RC 0. Both public and freshly
generated final source have:

```text
SHA256 = 28c6c853b163387581ebc8fabf510b0ddf516e4b7258ae61f9e37df7d8236ebb
```

The primitive input SHA-256 is
`ecd6f8d14f82820e2311884c18c60ccb94e94620a05753ca36d3c193da45f3ab`.
The unchanged source-input hashes recorded by generation are:

```text
K28SelectedRowLiteralData.lean
  2a7ab0e682db9b098a4b9562ae8be26e24a34afe272505a0ea3505054d3b3594
FullData/Payload.lean
  ca0afdb92da271577ec573b8d7c09a1915b90e6d0f1dbfb172ba76b59d6bb1bb
FullData/Projection.lean
  789b46c3f74f68db79b28efacb107218a1657bd08b6614a5b310b4d3d13086ad
```

These hashes identify inputs; the scripts additionally recompute the source
mapping, primitive gcd/Bézout and modular relations.

## Direct Lean checks before the final replay

After the coefficient-bound correction, the direct command

```text
lake env lean -j1 proof/K28PrimitiveModP1000000007.lean
```

ran from `2026-12-14T03:40:09.6680376Z` to
`2026-12-14T03:41:26.7651150Z`, RC 0. Private log:
`.scratch/k28-primitive-modular-direct-02/check.txt`. All 11 public data
 declarations have `#print sig`, raw `#print axioms`, and `assert_axioms_only`
checks. All 5 public generic declarations have the same audit. Only subsets of
`{propext, Classical.choice, Quot.sound}` occur. In particular:

```text
pilot_checked:          [propext, Quot.sound]
pilot_modular_relation: [propext, Classical.choice, Quot.sound]
```

During this direct compilation an independent resource sample observed the
actual `lean.exe` working set at 5194317824 bytes. This is an observed RSS, not
a claimed exact peak. Lean peak RSS is not measured by `replay.py`.

## Single replay

The single entry point is `PrimitiveModular/replay.py`. It requires native
Python 3.12, uses only the standard library, and writes all logs and receipts
to a new private directory:

```text
.venv\Scripts\python.exe research/elkies28-rank/checks/K28GlobalIndex/PrimitiveModular/replay.py `
  --primitive .scratch/k28-index-determinant/real-20261211t2103/primitive-bezout.txt `
  --out .scratch/k28-primitive-modular-replay-02
```

The independent verification inside this replay ran from
`2026-12-14T03:42:51.120767Z` to `2026-12-14T03:43:23.386142Z`, RC 0.
`GetProcessMemoryInfo` on the live verifier reported
`PEAK_WORKING_SET_BYTES=435814400`. It checked 92638 modular columns and
1429881 incidences, the complete two-term modular support, direct raw
positions, primitive gcd 1 and Bézout identity, and the final source/primitive
hashes above.

**Final replay-02 completed with return code 0.** The host wrapper ran from
`2026-12-14T03:42:50.9512326Z` to `2026-12-14T03:46:33.9697346Z`.
Its command receipts are:

| Command | UTC start | UTC end | RC |
|---|---|---|---:|
| `verify.py` | 03:42:51.037188 | 03:43:23.909698 | 0 |
| `lake build K28PrimitiveModP1000000007` | 03:43:23.909698 | 03:44:53.662148 | 0 |
| direct data `lake env lean -j1` | 03:44:53.662148 | 03:46:18.448571 | 0 |
| direct support `lake env lean -j1` | 03:46:18.448571 | 03:46:33.949766 | 0 |

All dates above are 2026-12-14. The private receipts are
`.scratch/k28-primitive-modular-replay-02/*.receipt.txt`; the host log is
`.scratch/k28-primitive-modular-replay-02-host/host.txt`. The Lake log explicitly
says `Built K28PrimitiveModP1000000007 (78s)`. Namespace-filtered raw `#print
axioms` parsing succeeded for all 11 direct-data and all 5 direct-support public
declarations, with only the allowed axioms. No raw axiom list was inferred from
compiler success alone.

Cache boundary: Lean 4.36.0 and the pinned Mathlib/dependency oleans are reused.
The failed first Lake build freshly built `K28PrimitiveModularSupport` in 12s;
the valid generated data module had not produced an olean. A direct `lean`
source check without `-o` does not produce that module olean. Thus the final
Lake build is the first valid generated-module build, not a cold rebuild of
Mathlib or the whole project. Direct data and support source checks are run
separately by the replay. No `K28Arithmetic.Audit` or whole-project cold build
is claimed.

## Failed attempts retained, not success receipts

- Initial candidate script had an incorrect repository-root `parents` index;
  preflight fixed it before matrix arithmetic.
- Requiring at most 64 mixed-sign terms and a nonzero right-hand side produced
  no candidate after the full modular pass. Relaxing the term cap found that the
  minimum nonzero-RHS mixed-sign column was column 1 with 66170 terms. That
  7.16 MB candidate was not compiled or committed; it is retained privately.
  The final pilot instead minimizes nonzero support without requiring mixed
  signs or a nonzero right-hand side, yielding two genuine terms.
- A zero-RHS bookkeeping bug caused `KeyError: 7762` in generation and then in
  the independent verifier's receipt writing. The verifier had already reached
  its receipt stage, but RC 1 was not accepted. Both scripts now use zero for an
  absent sparse RHS entry, and the complete replay was rerun.
- The first Lake build (`03:34:56.1997789Z`–`03:36:26.5193308Z`, RC 1) rejected
  the additional false inference `coefficientNat < modulus` from a 30-bit
  bound. `2^30 = 1073741824` is greater than `1000000007`; the theorem was
  corrected to the true 30-bit bound. The two actual modular declarations had
  already passed, but this failed build is not counted as a successful module
  build. Cached dependency replay produced many unrelated warnings; none is a
  fresh whole-project receipt.
- Host-side post-exit/parent memory readings of 0 and 4.883 MiB were invalid
  for the real Python arithmetic process and are not reported as peaks. The
  live-process verifier measurement above is the valid Python high-water mark.

## NOT YET

- No integer determinant or full integer primitive relation is embedded in this
  Lean component, and no selected-to-core elimination tape is instantiated.
- No numerical `Nat.card (V ⧸ R)` theorem, complete Smith/odd-primary data, or
  new unconditional odd-primary exclusion is obtained here.
- No actual `NumberField.classNumber K28Cubic.K`, regulator, unit-index,
  `hrows`, `hpi`, integer-kernel equality, or `rank_elkies28` theorem is claimed.
- No proof-flow red node is changed. Existing global-index and class-number
  goals remain open and must be reported as PARTIAL, not CLOSED.
