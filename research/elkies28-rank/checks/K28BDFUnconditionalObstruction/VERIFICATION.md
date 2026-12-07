# Verification: a Corollary 5.2 obstruction, not generation

The result proves, on the actual K28 maximal order, that the inequality required
by BDF Corollary 5.2 fails at every integer cutoff `1 < T ≤ 2^34`, including
200440. The retained 18300-term interval enumeration is supporting evidence only;
it is neither an axiom nor a class-group generation result.

The paper source is `.ultramath/smx3a2pac/m8/sources/OnBach.pdf`, SHA-256
`e619d0f0c52bfddd0316e354d72c1b3b7946d85a1cdcbad05aac990cf911fc78`, pp. 10–12,
equations (23)–(24). Its real tent summand is
`4 Λ_K(n) (1 − log n/log T)/(1+n)`, not the RH criterion's `2/sqrt(n)`.
The separate diagonal computation uses `New.vonMangoldtK`, preserving all
prime-ideal powers and the inertia filtration.

The CFT bounds `Λ_K(n) ≤ [K:Q] Λ(n)` and the rational Mertens estimate give
`S_uncond(T) ≤ 4[K:Q](log T+1)`. For real K28, this is `12(log T+1)`.
The actual discriminant and three-real-place bounds give `D(K28)>300`.
Therefore every cutoff in the stated range satisfies `S_uncond(T)<D(K28)`.
It cannot produce the theorem's required strict positive comparison.

Coordinator replay is in `verification/status.tsv`: two freshly elaborated
modules, with `REPLAY_OUT=.scratch/review-bdf/fresh` at the time of the check,
recompiled at 04:26:20–04:30:38Z and 04:30:38–04:34:38Z. All seven axiom reports
use only `propext`, `Classical.choice`, and `Quot.sound`; see
`verification/axioms.json` and the raw logs. `verification/Receipt.sha256` and
`receipt-check.log` pass after right-stripping carriage returns introduced by
staged-log normalization, without changing theorem text. Dependencies on the
established maximal-order and TotalReal caches remain adopted, not rebuilt in
this run. Lean 4.36.0 commit `611c117b…`, the pinned 14-entry LEAN_PATH,
`-j1`, private outputs, and `flock 9` were used.

No conclusion is asserted for `T>2^34`, arbitrary admissible test functions in
Theorem 5.1, ordinary generation, integral kernel exactness, or final rank.
The same directory's reproducible negative interval run merely rechecks the
displayed thresholds; it is not proof that small prime ideals fail to generate.
