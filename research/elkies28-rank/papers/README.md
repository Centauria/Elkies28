# Paper-specific proof repositories

This project keeps research on three papers in three local submodules. None of
the three papers is reproduced at main-theorem level, and the original Elkies
rank target is unchanged.

| submodule | committed content | use |
|---|---|---|
| `01-yuan-zhang-averaged-colmez/` | Eight batches: source provenance and six Wave-1 components | Each component's replay was rerun after relocation; 38 Lean sources |
| `02-dasgupta-kakde-brumer-stark/` | Five batches: provenance, complete Lemmas 3.1 and 3.9, bounded ramified correction, source/API checks | Relocated proof and full-declaration audits passed; 23 Lean sources |
| `03-dksw-brumer-stark-z/` | Preserved DKSW history plus later conditional/bounded components | Local proof packages. Recent work replaces old workspace paths with a pinned environment and explicit local replay cache; replay status is in that repository's `RELOCATION.md` |

Start with each repository's `README.md`, then read `RESULT.md` and the component
verification records. A clean axiom report establishes compilation/trust bounds,
not that a paper's main theorem follows.

See [SHARED_FOUNDATIONS.md](SHARED_FOUNDATIONS.md) for the measured import
overlap and how to organize genuinely shared `New`/`Lib` modules without
duplicating paper-specific results. [shared-import-analysis.json](shared-import-analysis.json)
contains the current direct-import counts, not a transitive dependency proof.

The historical migration logs, original paper files and bounded conditional
results remain differentiated from complete theorem reproductions. The expected
Lean 4.36 and pinned dependency context is recorded by the replay environment;
these are not independent from-scratch Lake installations merely by being
separate Git submodules.
