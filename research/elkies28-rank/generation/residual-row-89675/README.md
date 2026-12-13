# Residual row 89675: independently replayed localized relation

## Result

**Success, using one of the two permitted whole-file Lean attempts.** The new source
[proof/K28ResidualRow89675.lean](../../../../proof/K28ResidualRow89675.lean) proves a
genuine finite-support localized relation for exactly source row **89675**, residual-table
slot **3**, certified position **83421 = 83418 + 3**.

The public results are:

- `residualRow89675OrdinaryPrime_eq` (proof line 179): the 13 actual retained-prime/datum identities.
- `localizedResidualRow89675` (line 399): for every localized `Character`,
  `Amod.mulVec (characterEvaluation χ) (89675 : Fin 149155) = 0`.
- `certifiedRow_83421` (line 410): `certifiedRow (83421 : Fin 92618) = 89675`, via the
  literal goal `KrylovData.residualRow 3 = 89675` and `decide +kernel`.
- `localizedResidualRow89675_at_certifiedIndex` (line 416): transport of the source-row
  equation to the certified position.

No family/generation theorem, `hrows`, ordinary integral relation, `hgen`,
`ordinaryPiModTwo` surjectivity, global raw-prime injectivity, or final rank claim is used
or concluded.

## Literal input reconstruction

[generate.py](generate.py) rebuilds the row from the packed residual/CSR/inverse/keep tables,
`RelationInput.txt`, `Columns.txt`, actual raw-data leaves and Datum definitions. It also
independently replays the CSR words and performs a second integer/artifact check before
rendering the source. The complete rebuilt record matches Worker A only after those checks;
it is not used as substitute input data.

Residual slots `0,1,2,3` decode to sources `[34672,31408,139758,89675]`. Filtering to
source `< 133640` and nonempty literal CSR gives `[34672,31408,89675]`, independently
establishing both non-scalar ordinal **2** and selected ordinal **2** for this row.
See [input-certificate.json](input-certificate.json).

The actual producer line 89676 gives `a = 4299094192189`, `b = 5`. The signed algebraic norm
is positive:

```text
29791412467991128706367832112087072204968340750505274536851084728263096975360000000
= 2^20 * 3 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 * 19^2
  * 59 * 641 * 1193 * 1579 * 1621 * 5233 * 34457 * 44519
  * 78607 * 122719 * 254729 * 379277 * 560827
```

Its 21 nonzero raw entries split into **13 selected datums + 8 actual SmallNine entries**.
Every selected signed coefficient and genuine `rawPrincipalExponents` value is exactly
`1` (therefore also agreeing modulo 2). Data are:

| raw | retained after actual `invCode`, then `keep` | rational prime | datum |
|---:|---:|---:|---|
| 23 | 23 | 59 | `Elkies28.K28R000.datum008` |
| 126 | 126 | 641 | `Elkies28.K28R000.datum111` |
| 222 | 222 | 1193 | `Elkies28.K28R001.datum007` |
| 267 | 267 | 1579 | `Elkies28.K28R001.datum052` |
| 275 | 275 | 1621 | `Elkies28.K28R001.datum060` |
| 682 | 682 | 5233 | `Elkies28.K28R003.datum067` |
| 3634 | 3634 | 34457 | `Elkies28.K28R018.datum019` |
| 4539 | 4539 | 44519 | `Elkies28.K28R022.datum124` |
| 7744 | 7744 | 78607 | `Elkies28.K28R038.datum127` |
| 11560 | 11560 | 122719 | `Elkies28.K28R057.datum143` |
| 22408 | 22408 | 254729 | `Elkies28.K28Q012.datum191` |
| 32192 | 32192 | 379277 | `Elkies28.K28Q036.datum375` |
| 46029 | **46025** | 560827 | `Elkies28.K28Q071.datum212` |

The 8 SmallNine raw coordinates are `[1,2,6,8,9,10,12,13]`, with genuine below-primes
`[2,3,5,7,11,13,17,19]`; their nonzero signed coefficients are retained rather than deleted.
There are **0 deleted nonzero coordinates** and **0 unaccounted entries**. Finite selected-prime
injectivity is proved from equality of the actual prime-under-ℤ ideals and distinct rational
primes, not from global `rawPrime` injectivity. The norm cover accounts for every factor via
`c1`, SmallNine prime 3, or a selected datum. No GF(2) re-elimination, BNF, or broad class
computation was run.

## Lean receipt and axioms

The one attempt ran from the repository root:

```powershell
lake env lean -j1 `
  -o .lake/build/lib/lean/K28ResidualRow89675.olean `
  -i .lake/build/lib/lean/K28ResidualRow89675.ilean `
  proof/K28ResidualRow89675.lean
```

- Actual return code: **0**; elapsed: **79.0073177999875 s**; timeout bound: **720 s**; timed out: false.
- Source SHA-256 before/after: `1ca7dd35f6f379a485fabe7e2435a587f11738d1aa6a318372e34d3f6e9f7a31`.
- `.olean`: 3,173,688 bytes; SHA-256 `e01b36d5665615adefede11213ecdfd86753f3fb799d996e41e82115f6e897e6`.
- `.ilean`: 91,550 bytes; SHA-256 `da1db6f00603b81b5580a50a702a922d1d44d205a4a758bef44867f744787097`.
- stderr empty; only a non-fatal `unnecessarySimpa` warning at line 214. No second attempt was run.

The unfiltered [attempt1.stdout.log](attempt1.stdout.log) records all four
`assert_axioms_only` checks and independent `#print axioms` output:

| declaration | axioms |
|---|---|
| `residualRow89675OrdinaryPrime_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `localizedResidualRow89675` | `propext`, `Classical.choice`, `Quot.sound` |
| `certifiedRow_83421` | `propext`, `Quot.sound` |
| `localizedResidualRow89675_at_certifiedIndex` | `propext`, `Classical.choice`, `Quot.sound` |

[attempt1.result.json](attempt1.result.json) preserves the exact command, return code, hashes,
and artifact identities. [final-validation.json](final-validation.json) is the concise combined
receipt, checked by [validate_result.py](validate_result.py) against the source, full input
certificate, and both complete compiler output streams. [validation.stdout.log](validation.stdout.log)
records `FINAL_VALIDATION_RC=0`.

## Lead verification

The lead read the complete 436-line proof and independently replayed it. The
whole file passed with return code **0**, elapsed **80205 ms**, and unmodified
SHA-256 `1ca7dd35f6f379a485fabe7e2435a587f11738d1aa6a318372e34d3f6e9f7a31`.
The exact theorem signatures and four strict axiom assertions are in
[lead-replay.stdout.log](lead-replay.stdout.log); the compact process receipt
is [lead-replay-result.txt](lead-replay-result.txt).

The lead's [lead_verify.py](lead_verify.py) pins the producer by complete path
and redirects its proof target to the scratch `lead-generated.lean`. The
isolated run returned **RC 0**, confirmed the unchanged production hash and
byte-for-byte equality of the regenerated production source, and rebuilt the
exact 21-entry/13-datum/8-SmallNine data record. See
[lead-input-validation.result.txt](lead-input-validation.result.txt) and
[lead-input-validation.json](lead-input-validation.json).

The first wrapper expected a return value, while this producer instead writes
`verification.json`; that reader failure occurred after the successful input
and source replay, not in Lean. The wrapper now reads the actual receipt. The
previous trace is retained in `lead-input-wrapper-history.log` rather than
presented as a mathematical build result.

A real `lake build K28ResidualRow89675:leanArts` succeeded with return code
**0**, elapsed **94066 ms**, same source hash, and all four strict axiom audits.
See [registered-build.result.txt](registered-build.result.txt). The large
dependency transcript is not collected. Registry entries for this module and
for the previously replayed `K28ResidualRow31408` are retained together.
