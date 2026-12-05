# BDF/localization package

**Bounded general and actual-cubic-localized results; not analytic BDF generation, ordinary exactness, `g_S≤13`, or `rank_elkies28`.**

The `src/` tree contains the independently verified generic `hkill`, integer inclusion and surjectivity, exact multiplicative and mod-two kernels, ramified adapter and BDF class adapters, along with actual cubic small-prime coverage. `Certificate.log`, `Audit.log`, and `ThresholdAudit.log` come from the full fresh replay, with no dependence on ignored proof objects.

Generic lemmas which need an analytic premise or finite retained coverage keep it explicit (`hBDF` or its finite data), and are not being called proofs of that missing premise. Actual K28 coverage requires no analytic premise: degree-two `Nv=q²` gives a genuine norm-q cofactor whose class is inverse; degree-three `Nv=q³` forces the rational principal ideal. It is independently instantiated at `T=200440`.

`replay.sh` compiles 27 modules: 12 TauCeti dependency modules read from pinned package sources, followed by 15 adopted project modules. It does not use ignored proof olean files, does not reuse a complete build log from another run, and does not rebuild the completed raw-matrix/67 closures. Only fixed Lean 4.36 and Mathlib artifacts are imported.

`Receipt.sha256` hashes the fixed inputs and completed replay receipts but not the live console stream. The mathematical remaining tasks are BDF analytic generation, exact ordinary presentation, small-localized rank and dim W=2; this package does not solve those.
