# A/E acceptance notes from the B terminal-integration branch

Final audit notes. The B terminal proof itself and its exact evidence are in
`FINAL_ACCEPTANCE.md` and `DELIVERY_MANIFEST.md`.

## A (algebra / mod-two and two-primary)

Locally compiled and audited in this branch:

- `proof/K28AB1Final.lean`: both
  `ordinary_range_finrank_eq_twenty_of_raw_relations` and
  `ordinary_twoRank_eq_twenty_of_raw_relations_and_surjective` report only
  `[propext, Classical.choice, Quot.sound]`.
- `proof/K28AB3ModTwoExact.lean`: all six declarations report only the
  standard three axioms, including
  `fullDataModTwoRelations_eq_ker_of_raw_relations`,
  `ordinary_modTwo_range_finrank_eq_twenty_of_raw_relations`,
  `ordinary_modTwo_kernel_finrank_eq_92618_of_raw_relations` and
  `modTwoQuotientEquivRange_of_raw_relations`.
- `proof/K28OrdinaryRangeTwenty.lean` and
  `proof/K28OrdinaryAggregateBridge.lean` compile with only the standard
  three axioms; the logs are local, untracked files in
  `ordinary-nonscalar-acceptance/` and `ab1-acceptance/`.

The 11 ported A files are committed in the clean A commit
`2e0ed7e35711d211a9ae3c1a6600a5c61cda5bf8`; upstream is A repository HEAD
`a447f78fbafc6e9dfb08e966f5ac0c02fc56ebaa`, with per-file commit SHAs in
`DELIVERY_MANIFEST.md`.

A's later AB2/AB4-AB8/AB9 work and its large `K28FourData`/`K28ParityData`
closure are independent A-axis results. They were inspected in A's workspace
but are not dependencies of the original rank theorem and were not duplicated
here. No A aggregate olean was available to this branch, so A's AB9 terminal
was not used.

## E (ERH and analytic generation)

The E source was ported from line2 commit
`94d1bd37f2d0009974b86ad7dda66956ed1db2c6`, with OpenAI upstream
`0a7d702ba75db81ba09de7600adeefcd637588c1`. The local closure is 9229
modules with all sources present; 1080 OAI/ERH source files and 549 RouteE
source files are committed in the clean E commit
`2b66d5a7000a455d732b74fd52e6a11cb846d84f`. The three BDF sources and
`RouteE.OAIERH` were compiled locally, followed by the final wrapper; all
returned `rc=0`.

The locally compiled generation theorem is

```lean
Elkies28.RouteE.hgen_routeE_unconditional :
  Function.Surjective
    (K28OrdinarySemanticCompat.ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime)
```

Its type is definitionally the single premise consumed by
`K28OrdinaryFinalConsumer.rank_elkies28_of_ordinaryModTwo_surjective`.
The local OpenAI `dedekindZeta_criticalLine` audit is
`tmp-oai-axiom-test.log`; it reports only the standard three axioms. The port
manifest is `e_hgen_port_manifest.final.json` (closure 9229, missing sources 0,
source differences 0). The earlier E2/E3 work and its generated certificate
modules are part of E's upstream proof and were not recompiled as a separate
tree in this branch; the local `RouteE.OAIERH` and final wrapper provide the
terminal E input used here.

The full closure source scan (`e_hgen_closure_token_scan.json`) found no code
occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe` or
`skipKernelTC`; the Lean `assert_axioms_only` results remain authoritative.
