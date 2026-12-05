# Verification baseline with separated provenance

**Nothing in this package is the unconditional `rank_elkies28` proof.**

This batch distinguishes externally produced reports from fresh Linux proof-checking, and keeps actual source migrations separate from mere reports. It deliberately includes the four Lean 4.36 proof-body repairs needed by the real-sign closure and the actual literal-type/upstream adapter source instead of pretending `RealSignClosure.olean` alone is evidence.

| Component | Actual content |
|---|---|
| `lean36-migration/` | 67-stage status table where all project stages are 0 and the final Audit is 0, plus the five raw conditional-rank/lower-bound axiom reports. |
| `migration-sources/repairs/` | Proof-body-only repairs to NormalFieldModels, PrimeAboveFibres, ConductorDiscr and ExponentDiscriminant. The statements are not weakened. |
| `migration-sources/target/` | The exact FormalConjectures 434-line target source at commit `9097e2f`, source hash `e4067ad88d...`, metadata-only attribute shim, imported-target LowerBoundLocal (8,155-line original minus the duplicate 23-line curve block with only an import inserted), and the literal-type adapter from `type_of% @...rank_elkies28`. |
| `upstream-adapter/` | Its independent statuses and signatures. New adapter uses only the standard three axioms and has explicit `hg≤13`; original upstream `rank_elkies28` is separately reported as containing `sorryAx` and is not the new proof. |
| `external-provenance/` | `STATUS.md`-linked external build/exact audit JSON and reproduction instructions from the Windows source report. They are not relabelled as Linux executions, and not represented as complete preservation of every Windows phase log. |
| `local-replay/` | Actual fresh replay compiler graph, 1351-entry plan and success receipt. `RawMatrixCertificate/src/` already holds the byte-identical 1351 valid Lean sources read for this replay. |

`migration-sources/target/EllipticCurveRank.lean` retains the **pre-existing** upstream `sorry` declarations because it is an unmodified ambient source, not a claimed final proof. This is an intentional, explicit exception to “no new proof holes”: nothing newly authored here relies on the ambient theorem with `sorryAx`. The newly constructed adapter is conditional on the exact `classTorsionRank2 ≤ 13` premise and has standard axioms alone, proven by its axiom report.

The complete raw-matrix replay, 67-stage closure and upstream adapter replay are **existing checked receipts** from earlier independent work. They are not re-run with this metadata commit. This package contains proof replay scripts/sources and audit logs for checking how those receipts arose, not giant raw build trees or `.olean` files.

The remaining mathematical goal is still `g_S≤13` (and hence the main Lean theorem), not merely finalizing the adapter.

`migration-sources` had trailing whitespace on several lines, predominantly the
long `LowerBoundLocal.lean`. Only that whitespace has been right-stripped; no proof
or statement was edited. This is a disclosed formatting adaptation, not another
unverified source body rewrite. `FORMATTING.sha256` records the resulting bytes.
The normalized `LowerBoundLocal` and its literal target adapter are recompiled as
`NormalizedWhitespace-{LowerBoundLocal,UpstreamTargetAdapter}.log` below.
