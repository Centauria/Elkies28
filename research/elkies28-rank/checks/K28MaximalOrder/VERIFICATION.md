# Batch 1 — actual K28 maximal-order certificate

**Scope:** bounded mathematical components for Elkies28; not `g_S ≤ 13` and not `finrank ℤ elkies28.Point = 28`.

## Sources genuinely moved into the project’s tracked area

`src/` contains fresh copies of the independently reviewed index and maximal-order
proofs, plus the three dependencies required to avoid using any ignored proof cache.
The original `.scratch`/`.ultramath` notes and member histories remain unchanged.
These are byte-preserving adoptions, not renamed goal wrappers.

For `K28MaximalClosure.lean`, one trailing space after `using hymem'` was stripped to
satisfy `git diff --cached --check`. This is only a whitespace normalization; no proof
term, statement, import, or hypothesis changed. Its post-normalization hash is recorded
in `SHA256SUMS` after the fresh replay.

## Reproduction

Run `bash replay.sh` from the component directory, optionally setting a new
`REPLAY_OUT` for a separate run. The script refuses to overwrite an existing status
manifest, checks the exact 14-entry pinned Lean 4.36 path, rejects `/opt`
Lean/Mathlib, and compiles every one of these 13 modules with `-j1` under the shared
`compile.lock`.

Only the pinned Lean 4.36 and Mathlib artifacts are cached. There is no dependency on
`.scratch` or `.ultramath` K28 proof artifacts, no ledger-generated `Fact`, no new
axiom, no `sorry`, no `admit`, no `native_decide`, and no `External.*` input.

Expected output: all 13 modules exit 0 and 91 raw `#print axioms` reports (with
universe suffixes normalized) are subsets of `{propext, Classical.choice, Quot.sound}`.
The exact two audit logs are copied into `verification/`, whose `SUCCESS.txt`,
`status.tsv`, `environment.txt`, and `axioms.json` are copied from that completed run.

## Accepted content and boundary

* `candidateIndex_eq_one`, `lattice_eq_chosenIntegralLattice`, and
  `Dfield_eq_numberField_discr` establish the full maximal-order lattice and its
  genuine discriminant.
* `maximalIntBasis` is a literal integral `ℤ`-basis with entries `1/theta/etaO`;
  `discr_maximalIntBasis` identifies its discriminant.
* The index certificate `discr_eq_fieldDiscr_mul_thetaIndex_sq` is independent of
  this equality, and the seven candidate index primes are exclusions, not an
  assertion that all of them divide the index.

The next chain-wide inputs — ordinary generation/exactness of the retained class
factor base, small-localized rank, dim W=2, and BDF analytics — remain outside this
batch. The ledger goal stays `NOT YET`.

`verification/replay.stdout.log` is the console stream and is intentionally not in
`SHA256SUMS`: the invoking shell may append final status text after the manifest is
written. The immutable status table, audit logs, axiom set, environment and SUCCESS
receipt are hashed instead; `sha256sum -c SHA256SUMS` passes byte-for-byte.
