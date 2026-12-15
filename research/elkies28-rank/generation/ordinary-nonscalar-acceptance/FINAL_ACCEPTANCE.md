# Final acceptance — the original rank-28 theorem

Date: 2026-12-15 (Asia/Shanghai)
Repository: `D:\Spaces\Lean\Elkies28-line1`
Branch: `local/k28-ab-localized-mod2`
Base commit: `118d3a8d30bfd4a532a276748903a9fb0c67d084`

## Verdict

The original Lean theorem is compiled with no mathematical hypotheses:

```lean
theorem rank_elkies28 :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28
```

It is the root declaration in `proof/K28RouteEUnconditionalRank.lean`:

```lean
theorem rank_elkies28 :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28OrdinaryFinalConsumer.rank_elkies28_of_ordinaryModTwo_surjective
    Elkies28.RouteE.hgen_routeE_unconditional
```

The final theorem uses only the three permitted axioms:

```text
'rank_elkies28' depends on axioms: [propext, Classical.choice, Quot.sound]
axioms ok: rank_elkies28 uses [propext, Classical.choice, Quot.sound]
```

This is the output of the independent audit file
`research/elkies28-rank/generation/ordinary-nonscalar-acceptance/final_audit.lean`
(log `final-rank-audit.log`), compiled with the locked toolchain:

```powershell
lake env lean -M 65536 -j 1 research\elkies28-rank\generation\ordinary-nonscalar-acceptance\final_audit.lean
```

The audit of the wrapper directly (log
`e-hgen-port-logs/K28RouteEUnconditionalRank.log`) reports the same signature
and the same three axioms. No `sorry`, `admit`, new axiom, `native_decide`,
`unsafe` declaration, GRH/ERH hypothesis wrapper or external witness remains in
the theorem's proof term.

## Accepted proof chain

### 1. The generated non-scalar aggregate

The 1337 Batch sources, 1337 BatchInterval sources, 93 Block sources and 149
generated aggregates were built locally from the `origin/main` source tree
`e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb`. The pipeline completed all stages
with no failures:

| stage | result | summary |
|---|---|---|
| batches | 1337/1337, exit 0, `failed=[]` | `incremental-logs/summary-batches.json` |
| batchintervals | 1337/1337, exit 0, `failed=[]` | `incremental-logs/summary-batchintervals.json` |
| aggregates1 | 134/134, exit 0 | `incremental-logs/summary-aggregates1.json` |
| aggregates2 | 14/14, exit 0 | `incremental-logs/summary-aggregates2.json` |
| final aggregate | 1/1, exit 0 | `incremental-logs/summary-final.json` |

The generated-artifact audits report:

```text
stage=batches checked=1337 bad=0
stage=batchintervals checked=1337 bad=0
stage=aggregates checked=149 bad=0
```

The final aggregate is
`NonScalar.GeneratedAggregates.R000000R133640`, compiled with:

```powershell
lake env lean -M 65536 -j 1 -o .lake\build\lib\lean\NonScalar\GeneratedAggregates\R000000R133640.olean -i .lake\build\lib\lean\NonScalar\GeneratedAggregates\R000000R133640.ilean proof\NonScalar\GeneratedAggregates\R000000R133640.lean
```

Its log records:

```text
Elkies28.NonScalar.GeneratedAggregates.R000000R133640.ordinaryPiOn_0_133640
  depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. The all-rows bridge and the mod-two range

`proof/K28OrdinaryAggregateBridge.lean` supplies
`ordinaryRows_of_aggregate`, which combines the non-scalar interval
`0 ≤ i < 133640` with the scalar tail `133640 ≤ i < 149155` (proved in
`K28ScalarFactorization.ordinaryPi_A_allScalarRows` in
`K28ScalarAllIntervals.lean`). The terminal consumer is
`proof/K28OrdinaryFinalConsumer.lean`. Its checked signatures (log
`final-consumer.log`) are:

```lean
theorem ordinaryPiOn_0_133640 :
    NonScalar.OrdinaryPiOn 0 133640

theorem ordinaryRows_all (i : Fin 149155) :
    K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0

theorem ordinaryRange_finrank_eq_twenty :
    Module.finrank (ZMod 2)
      (LinearMap.range (ordinaryPiModTwo ordinaryPrime)) = 20

theorem rank_elkies28_of_ordinaryModTwo_surjective
    (hgen : Function.Surjective (ordinaryPiModTwo ordinaryPrime)) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28
```

The terminal consumer was compiled with:

```powershell
lake env lean -M 65536 -j 1 -o .lake\build\lib\lean\K28OrdinaryFinalConsumer.olean -i .lake\build\lib\lean\K28OrdinaryFinalConsumer.ilean proof\K28OrdinaryFinalConsumer.lean
```

and its `assert_axioms_only` reports only
`[propext, Classical.choice, Quot.sound]`.

### 3. The E generation theorem

The sole remaining premise of the consumer is discharged by
`Elkies28.RouteE.hgen_routeE_unconditional`, whose type is definitionally

```lean
Function.Surjective (K28OrdinarySemanticCompat.ordinaryPiModTwo
  K28OrdinaryPresentation.ordinaryPrime)
```

The E source was ported from the E repository at line2 commit
`94d1bd37f2d0009974b86ad7dda66956ed1db2c6`. The local closure is 9229 modules,
with all sources present; the three cutoff-generalized BDF source files and
`RouteE.OAIERH` were compiled locally in this workspace. The local OAI authority
theorem is `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`
(OpenAI upstream `0a7d702ba75db81ba09de7600adeefcd637588c1`); its local
`#print axioms` audit (`tmp-oai-axiom-test.log`) reports only the standard
three axioms. The port manifest records the 9229-module closure, zero missing
sources and the four locally compiled modules:
`e_hgen_port_manifest.final.json`.

The local E build compiled, in order,
`K28BDFQuadraticSelector`, `K28BDFQuadraticZeroFree`, `K28BDFPrimePower`,
`RouteE.OAIERH`, and the final wrapper. All five steps returned `rc=0`
(`e-hgen-port-build.log`). The final wrapper was compiled with:

```powershell
lake env lean -M 65536 -j 1 -o .lake\build\lib\lean\K28RouteEUnconditionalRank.olean -i .lake\build\lib\lean\K28RouteEUnconditionalRank.ilean proof\K28RouteEUnconditionalRank.lean
```

## A-axis audit status

`proof/K28AB1Final.lean` and `proof/K28AB3ModTwoExact.lean` are locally
compiled and their declarations report only the three permitted axioms. AB1
supplies `ordinary_range_finrank_eq_twenty_of_raw_relations`; AB3 records the
mod-two kernel exactness and quotient statements. The hidden-character
dependencies (`K28HiddenCharacterBasis`, `K28HiddenDimension`,
`K28HiddenKummerData`, `K28HiddenProduct`, `K28JointIndependence`,
`K28ResidueLocalBridge`, `K28RetainedLocalRank`, `K28RetainedQuadratic`,
`K28SquareProduct`) are compiled and audited under the standard three axioms.
A's later AB2/AB4-AB8/AB9 algebra is an independent A-axis delivery and is not
a dependency of this rank theorem; its large generated closure was not
duplicated here. Details and upstream SHA values are in
`DELIVERY_MANIFEST.md`.

## Source provenance and exclusions

- A sources: A repository HEAD
  `a447f78fbafc6e9dfb08e966f5ac0c02fc56ebaa`; the 11 ported files and their
  per-file upstream commit SHAs are listed in `DELIVERY_MANIFEST.md`.
- E sources: line2 `94d1bd37f2d0009974b86ad7dda66956ed1db2c6`; OpenAI upstream
  `0a7d702ba75db81ba09de7600adeefcd637588c1`; 1080 OAI/ERH source files and
  549 RouteE source files, plus the three BDF source updates. The local-only
  `proof/RouteE/CoverageSeventeen.lean` experiment is not part of the delivery.
- Generated non-scalar sources: `origin/main` commit
  `e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb`; not committed here, as required.
  This tree is a build prerequisite for the final aggregate and the final
  consumer. The local copy has 3268 generated files equal to `origin/main`
  (the sole textual difference is a trailing blank line in `OrdinaryPiOn.lean`).
- No `.olean`, `.ilean`, `.lake` content, build log, driver script or generated
  NonScalar tree is part of the clean commits. The audit logs and scripts used
  for acceptance remain local, untracked files; the committed record contains
  only documentation.

## Reproducibility notes

- The exact toolchain is Lean 4.36.0, commit
  `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The `lean-toolchain` SHA256 is
  `098E66771DC0DB1BB11F2EE26D94FDFD4385F6955E3E3F44431AA87A97C1CD96`;
  `lake-manifest.json` SHA256 is
  `199DD37F613FC7088CA36BD1FA4BAE4E7DB9798971FA78170F5E6B2271875DDC`.
- Use the direct `lake env lean` commands and the scripts in this directory;
  do not run a broad `lake build` for acceptance, because the generated
  NonScalar/RouteE/OAI closure is intentionally outside the submitted tree.
- The clean local commit series is listed in `DELIVERY_MANIFEST.md`. The old
  mixed local commit `52319183` (before the history cleanup) is preserved on
  the local backup branch `backup/pre-clean-split-52319183` and is not part of
  the clean delivery.
- No remote push and no merge into `main` was performed.

## Final statement

The final theorem is local, unconditional and audited under the standard
`propext`, `Classical.choice`, `Quot.sound` triple. The generated aggregate,
the B bridge/terminal consumer, E's generation theorem and the final wrapper
are all present in the declared source commits; the large generated tree and
build artifacts remain external prerequisites, not committed proof sources.
