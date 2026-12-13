# Residual row 31408: exact replay and Lean validation

## Result

**Success.** Exactly one genuine finite localized row case was proved and compiled:
source row **31408**, actual `KrylovData.residualRow` residual-table index **1**,
therefore certified position **83418 + 1 = 83419**. The production source is
[proof/K28ResidualRow31408.lean](../../../../proof/K28ResidualRow31408.lean).
This is not a full-family, ordinary-generation, or final-rank result.

The four public results are:

- [K28ResidualRow31408.lean:179](../../../../proof/K28ResidualRow31408.lean#L179):
  `residualRow31408OrdinaryPrime_eq`, the 11 actual retained-prime/datum identities.
- [K28ResidualRow31408.lean:389](../../../../proof/K28ResidualRow31408.lean#L389):
  `localizedResidualRow31408`, proving for every actual localized `Character` that
  `Amod.mulVec (characterEvaluation χ) (31408 : Fin 149155) = 0`.
- [K28ResidualRow31408.lean:400](../../../../proof/K28ResidualRow31408.lean#L400):
  `certifiedRow_83419`, whose proof changes the goal to the actual branch
  `KrylovData.residualRow 1 = 31408` and closes it with `decide +kernel`.
- [K28ResidualRow31408.lean:406](../../../../proof/K28ResidualRow31408.lean#L406):
  `localizedResidualRow31408_at_certifiedIndex`, transporting the relation to
  `certifiedRow (83419 : Fin 92618)`.

The first theorem is instantiated directly by
`Elkies28.K28LocalizedFiniteSparseSupport.Amod_mulVec_characterEvaluation_of_finite_bad_support`.
There is no ordinary-`Pi` row hypothesis, `hgen`, mod-square surjectivity, global raw-prime
injectivity, GRH, `hrows`, `sorry`, `admit`, `native_decide`, or dummy universal-coordinate
fallback.

## Independently replayed exact data

[generate.py](generate.py) is the local cloned/narrowed generator and verifier. It reads
the lead-replayed Worker-A [pilot.json](../residual-relation-batch/worker-a/pilot.json)
only to select and compare the record with `sourceRowTested = 31408`. It independently
rebuilds that record from the actual packed and raw files before rendering the Lean source.
Neither Worker-A files nor either existing proof template was modified.

The replay decodes residual slot 1 and the source row's packed CSR code, retaining every
base-`131072 * 32 = 4194304` word in [input-certificate.json](input-certificate.json).
It reads producer line 31409 and obtains:

```text
a = -6980212182347
b = 2
Algebra.norm ℤ (scaledRaw a b) =
  -1501518749642976517997377846187612034298314005448251173444852688996069376000000000
```

Thus the actual sign is **negative**, and the ideal absolute norm is the displayed natural
absolute value. Its complete 19-prime factorization, retained in the source, is

```text
2^21 * 3^2 * 5^9 * 7^4 * 11^2 * 13^4 * 17^5 * 19^2
* 547 * 797 * 1129 * 9419 * 24077 * 28547 * 31511
* 304021 * 399853 * 706631 * 1110349.
```

The 21 nonzero CSR entries split into 11 selected datums and 10 explicit SmallNine entries.
Every selected coefficient and raw principal exponent is exactly 1. The selected raw data
are:

| raw | retained via `invCode`, then `keep` | rational prime | datum |
|---:|---:|---:|---|
| 107 | 107 | 547 | `Elkies28.K28R000.datum092` |
| 153 | 153 | 797 | `Elkies28.K28R000.datum138` |
| 211 | 211 | 1129 | `Elkies28.K28R000.datum196` |
| 1158 | 1158 | 9419 | `Elkies28.K28R005.datum143` |
| 2677 | 2677 | 24077 | `Elkies28.K28R013.datum062` |
| 3067 | 3067 | 28547 | `Elkies28.K28R015.datum052` |
| 3346 | 3346 | 31511 | `Elkies28.K28R016.datum131` |
| 26316 | 26316 | 304021 | `Elkies28.K28Q022.datum099` |
| 33738 | 33738 | 399853 | `Elkies28.K28Q040.datum321` |
| 56844 | **56822** | 706631 | `Elkies28.K28Z009.datum427` |
| 86406 | **86182** | 1110349 | `Elkies28.K28Z038.datum989` |

No raw-equals-retained assumption is used; the last two nonidentity round trips are proved.
The selected rational primes are pairwise distinct, and the finite ordinary-prime injectivity
proof uses the underlying rational-prime-under ideals, not IDs alone. For each datum the replay
checks its actual raw leaf and `RootCert` source, root and translated-root arithmetic,
`p ∤ b`, `p ∤ c1`, norm divisibility and exact exponent bounds, and decoded coefficient.
The production `raw_at_cert` uses `rawPrincipalExponents_primeOfCert_of_norm`, including
the real raw `c1` correction rather than substituting a parity assumption.

The 10 bad entries are

```text
raw:    [1,2,5,6,8,9,10,11,12,13]
below:  [2,3,5,5,7,11,13,17,17,19]
field:  [19,4,6,7,5,3,5,2,5,3]
```

For each, the Lean proof uses the actual raw column's `below (rawPrime c)` rational prime and
its SmallNine membership. There are **0 deleted nonzero coordinates** and **0 unaccounted
entries**; nonzero SmallNine entries are not silently deleted or claimed to vanish as
coordinates. The factor cover accounts for every prime through `c1`, the other SmallNine
prime 3, or a selected datum. No general factorization, BNF, class computation, or GF(2)
re-elimination was run.

The independent second integer/artifact pass succeeded, and the complete rebuilt record
(after normalizing only the human-readable validation-status sentence) exactly equals the
selected lead-replayed Worker-A record. See [verification.json](verification.json) for the
source-generation receipt and [final-validation.json](final-validation.json) for the final
combined result. The input certificate also records source hashes for all actually used
packed tables, raw leaves, root data, and semantic inputs; it does not contain the general
matrix dataset.

## Lean attempt and artifacts

Only **one** of the two permitted complete whole-file attempts was used. It ran from the
repository root, single-threaded, with explicit outputs and a 720-second timeout:

```powershell
lake env lean -j1 `
  -o .lake/build/lib/lean/K28ResidualRow31408.olean `
  -i .lake/build/lib/lean/K28ResidualRow31408.ilean `
  proof/K28ResidualRow31408.lean
```

Measured result:

| item | value |
|---|---|
| actual return code | **0** |
| elapsed wall time | **125.4645536999742 seconds** |
| timed out | false |
| source SHA-256 before and after | `5ac0bfb17faabfe16327fe6d859ec4ad2839b26bfcf3ea0a2787bb9609ef57fb` |
| source changed while Lean ran | false |
| stderr | empty |
| warnings | one non-fatal `unnecessarySimpa` linter warning at line 214 |

Produced artifacts:

- [.lake/build/lib/lean/K28ResidualRow31408.olean](../../../../.lake/build/lib/lean/K28ResidualRow31408.olean),
  2,863,704 bytes, SHA-256 `605abb3c3ad82352273cfe7c90e5581c80832d1788d50b067ff7b6ac8c516703`.
- [.lake/build/lib/lean/K28ResidualRow31408.ilean](../../../../.lake/build/lib/lean/K28ResidualRow31408.ilean),
  89,636 bytes, SHA-256 `f1b37eaad307f8bd38b4ed784cc2b08e7c299104f4e584ebd02f4a6c931cf259`.

The exact process receipt is [attempt1.result.json](attempt1.result.json), with compiler
output in [attempt1.stdout.log](attempt1.stdout.log) and the empty error stream in
[attempt1.stderr.log](attempt1.stderr.log). The timeout-capable runner is
[run_lean.py](run_lean.py). No second Lean attempt was needed or run.

## Strict axiom audit

The production file imports `K28Audit.AxiomCheck` and executes `assert_axioms_only` on all
four public results. The successful compiler log reports:

| declaration | recorded axioms |
|---|---|
| `residualRow31408OrdinaryPrime_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `localizedResidualRow31408` | `propext`, `Classical.choice`, `Quot.sound` |
| `certifiedRow_83419` | `propext`, `Quot.sound` |
| `localizedResidualRow31408_at_certifiedIndex` | `propext`, `Classical.choice`, `Quot.sound` |

The log also contains `#print sig` signatures and independent `#print axioms` output for
lead inspection. There are no hidden declarations in the permitted proof scope.

## Reproduction boundary

The exact external replay and deterministic source rendering can be rerun with the bundled
Python, with assertions enabled:

```powershell
python -B research/elkies28-rank/generation/residual-row-31408/generate.py
```

It writes only the owned production source and files in this research directory. Its output
status deliberately says Lean compilation is pending because the generator itself never
launches Lean and must not infer compiler success. The final compiler evidence remains in
[attempt1.result.json](attempt1.result.json) and [final-validation.json](final-validation.json).
The attempt runner refuses to overwrite an existing attempt receipt.

All task-owned source and research paths remained within the requested scope. The only
required outputs outside those paths are the two explicitly requested Lean cache artifacts.

## Lead verification (independent of the producer)

The lead read the complete 426-line production source and replayed it in a fresh
single-threaded Lean process. The result is **RC 0**, elapsed **124846 ms**, with
exactly producer SHA-256
`5ac0bfb17faabfe16327fe6d859ec4ad2839b26bfcf3ea0a2787bb9609ef57fb`.
The source hash did not change. All four declared axiom assertions passed.
See [lead-replay-result.txt](lead-replay-result.txt) and the unfiltered
[lead-replay.stdout.log](lead-replay.stdout.log).

The lead's [lead_verify.py](lead_verify.py) pins the producer by its complete
file path and redirects its target to scratch `lead-generated.lean`. The separate
input replay returned 0 and reported that the original production file was
unchanged and that both files had the source hash above. It is stored in
[lead-input-validation.result.txt](lead-input-validation.result.txt) and
[lead-input-validation.json](lead-input-validation.json). The scratch source,
Python caches, and broad build transcript are intentionally not collected.

The original lead tool wrapper's first `import generate` resolved an ambiguous
module name and failed outside Lean with `AttributeError: USED_SOURCES`.
It was replaced by `importlib.util.spec_from_file_location` using the actual
`generate.py` path. This tooling failure is not reported as a semantic or Lean
failure; the corrected wrapper's complete replay is successful.

The module was registered by `lakefile.toml`. A real `lake build
K28ResidualRow31408:leanArts` returned **RC 0** in **131390 ms**, with all four
strict axiom checks and the same source hash. The compact receipt is
[registered-build.result.txt](registered-build.result.txt). The large dependency
transcript remains uncollected, while the independently preserved lead log gives
full theorem signatures and strict axiom assertions.
