# Ordinary non-scalar aggregate acceptance status

Final status for the B terminal-integration branch. The generated NonScalar
tree is an external source prerequisite from `origin/main` commit
`e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb`; it is not committed here.

## Verdict

The original theorem is compiled and audited:

```lean
theorem rank_elkies28 :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28
```

Its only axioms are:

```text
[propext, Classical.choice, Quot.sound]
```

The independent audit is `final_audit.lean` / `final-rank-audit.log`. The
terminal wrapper is `proof/K28RouteEUnconditionalRank.lean`; the all-rows
consumer is `proof/K28OrdinaryFinalConsumer.lean`. Full acceptance details,
provenance and commands are in `FINAL_ACCEPTANCE.md` and
`DELIVERY_MANIFEST.md`.

## Clean source commits

Branch: `local/k28-ab-localized-mod2`

- base: `118d3a8d30bfd4a532a276748903a9fb0c67d084`
- A port: `2e0ed7e35711d211a9ae3c1a6600a5c61cda5bf8`
- B bridge: `9d6ecf085a3289309a73098b1a8d2dcdf0dbbe24`
- E port: `2b66d5a7000a455d732b74fd52e6a11cb846d84f`
- B terminal: `9847cdea7ae46ead5c071cb506e6eb5af59acf80`
- final docs/acceptance commit: the commit containing this file

The old mixed commit `52319183` is preserved only on the local branch
`backup/pre-clean-split-52319183` and is not part of the delivery. The tree is
not pushed and `main` is not merged.

## Build result

- Batches: 1337/1337, exit 0, `failed=[]`.
- BatchIntervals: 1337/1337, exit 0, `failed=[]`.
- Aggregates: 134 level-1, 14 level-2 and the final
  `R000000R133640`; audit `checked=149 bad=0`.
- Final consumer: compiled with `-M 65536 -j 1`; `ordinaryRows_all` covers all
  149155 rows and `ordinaryRange_finrank_eq_twenty` is unconditional.
- E hgen: the 9229-module source closure was ported; the three BDF modules and
  `RouteE.OAIERH` were compiled locally, followed by
  `proof/K28RouteEUnconditionalRank.lean`. All returned `rc=0`.
- The final audit reports only `[propext, Classical.choice, Quot.sound]`.

The build was done with direct `lake env lean` commands and the scripts in
this directory, not with a broad `lake build`.

## Scope

The huge generated NonScalar tree, `.olean`/`.ilean` files, `.lake` caches,
raw build logs and the three pre-existing modified replay JSON files are not
part of the clean commits. Selected small audit logs and the build/acceptance
scripts remain local, untracked files; only the acceptance documentation is
committed. The earlier restricted-replay report in `README.md` is historical;
it records missing oleans and resource aborts, not a mathematical refutation.
