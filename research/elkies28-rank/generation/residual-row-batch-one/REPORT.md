# Residual row batch one: compiled-and-audited

The requested briefing path `worker-b/pilot.json` does not exist. The existing
`worker-b/discovery.json` was used as bounded discovery only; no external matrix truth is assumed by Lean.

| attempt | elapsed seconds | return code | timed out | source hash matches current | OLean hash |
|---:|---:|---:|:---:|:---:|---|
| 1 | 92.282 | 1 | false | false | `None` |
| 2 | 287.771 | 0 | false | true | `b876bb73f3f1f78e6d55be3de60ea25475fc9dacb6cd647cc2908544e0b50f04` |

The 12 declared results cover, for each of the four actual rows: the direct
localized matrix relation, literal certified-index bridge, and transported relation.
`assert_axioms_only` is present for each result; a compiled status requires the latest
whole-file attempt to have actual return code zero, explicit OLean/ILean artifacts, and
an unchanged matching source hash.

Source SHA-256: `9f69b79d7d6f01a9e939dd5ff657b4c365b43bc1d69ac9514c094495ef996232`.

Deterministic input replay: `python -B research/elkies28-rank/generation/residual-row-batch-one/generate.py --check`.

Compiler logs and exact receipt JSON files are retained beside this report; see `report.json`
for every exit code, artifact hash, theorem name, and raw-data validation result.
