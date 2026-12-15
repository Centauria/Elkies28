# Delivery manifest — B terminal integration

This manifest is for an independent Integration branch. It records the clean
source commit series, upstream origins and SHAs, the external build
prerequisites and the exact acceptance evidence. No remote push and no merge
into `main` was performed.

## Clean source commit series

Branch: `local/k28-ab-localized-mod2`

| order | commit | contents |
|---|---|---|
| base | `118d3a8d30bfd4a532a276748903a9fb0c67d084` | pre-existing base (`record pending aggregate replay and route-transition boundary`) |
| A port | `2e0ed7e35711d211a9ae3c1a6600a5c61cda5bf8` | 11 A sources + `lakefile.toml` A globs |
| B bridge | `9d6ecf085a3289309a73098b1a8d2dcdf0dbbe24` | `proof/K28OrdinaryRangeTwenty.lean` + lakefile entry |
| E port | `2b66d5a7000a455d732b74fd52e6a11cb846d84f` | 1080 OAI sources + 549 RouteE sources + 3 BDF updates + E/OAI lakefile globs |
| B terminal | `9847cdea7ae46ead5c071cb506e6eb5af59acf80` | `proof/K28OrdinaryFinalConsumer.lean`, `proof/K28RouteEUnconditionalRank.lean` + lakefile entries |
| acceptance/docs | this commit (the commit containing this manifest) | final acceptance documentation, provenance and this delivery manifest (no logs or scripts) |

The earlier local commit `52319183e29ef437bafc58c5385eae81db6fe2a1`
mixed A-port and B files. It is preserved only on the local backup branch
`backup/pre-clean-split-52319183` and is not part of the clean delivery.

## Upstream origins

### A sources

Upstream A repository HEAD used for the copy:
`a447f78fbafc6e9dfb08e966f5ac0c02fc56ebaa`.

| file | upstream last-modification commit |
|---|---|
| `proof/K28AB1Final.lean` | `cc96a9724c92520c5701b02bbedb17c1c3c6a287` |
| `proof/K28AB3ModTwoExact.lean` | `671ef923ca144d77afc0a714ad26474eef47a55c` |
| `proof/K28HiddenCharacterBasis.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28HiddenDimension.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28HiddenKummerData.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28HiddenProduct.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28JointIndependence.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28ResidueLocalBridge.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28RetainedLocalRank.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28RetainedQuadratic.lean` | `778b9df1daef345561c6e7d91719f061adacf73b` |
| `proof/K28SquareProduct.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |

A's later AB2/AB4-AB8/AB9 algebra is not a dependency of the original
rank theorem and is not included in this delivery. AB1 and AB3 are locally
compiled and standard-axiom audited under the clean A commit; see
`COMPONENT_ACCEPTANCE.md`.

### E sources

- E repository: `D:\Spaces\Lean\Elkies28-line2`
- Upstream line2 commit used for the port:
  `94d1bd37f2d0009974b86ad7dda66956ed1db2c6`
- OpenAI ERH upstream commit:
  `0a7d702ba75db81ba09de7600adeefcd637588c1`
- Ported: 1080 OAI/ERH source files, 549 RouteE source files, and the three
  BDF source updates (`K28BDFPrimePower`, `K28BDFQuadraticSelector`,
  `K28BDFQuadraticZeroFree`, generalized from the literal cutoff `200440` to
  arbitrary `T`, retaining the old `200440` theorems).
- The local-only experiment `proof/RouteE/CoverageSeventeen.lean` is excluded.
- Closure recorded by the port manifest: 9229 local modules, 0 missing sources,
  0 source differences, and 4 modules compiled locally in this workspace
  (`e_hgen_port_manifest.final.json`). The local OpenAI
  `dedekindZeta_criticalLine` audit is `tmp-oai-axiom-test.log`; the final E
  generation theorem is `RouteE.hgen_routeE_unconditional`.

### Generated non-scalar tree (external prerequisite)

- Repository source: `origin/main`
  `e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb`.
- 3268 generated files (1337 Batches, 1337 BatchIntervals, 93 Blocks,
  149 aggregates, plus support files) totaling about 5.2 GB.
- The local copy matches `origin/main` under Git's clean filter; the only
  textual difference is a missing trailing blank line in
  `proof/NonScalar/OrdinaryPiOn.lean`.
- This tree and its build artifacts are not committed. An Integration branch
  must supply this generated tree (or equivalent generated source) to rebuild
  the aggregate. It is required for `K28OrdinaryFinalConsumer.lean` and the
  final wrapper.

## Build and acceptance evidence

The complete build was produced in the local workspace with the locked
Lean 4.36.0 toolchain; no acceptance step used a broad `lake build`.
The evidence paths in the table below are local, untracked files; they are not
part of the committed delivery. The committed record is the documentation only.

| artifact | evidence |
|---|---|
| Batch stage | `incremental-logs/summary-batches.json` (1337, `failed=[]`), `audit-batches.out.log` (`bad=0`) |
| BatchInterval stage | `incremental-logs/summary-batchintervals.json`, `audit-batchintervals.out.log` (`bad=0`) |
| aggregate levels | `summary-aggregates1.json`, `summary-aggregates2.json`, `summary-final.json`, `audit-aggregates.out.log` (`checked=149 bad=0`) |
| aggregate theorem | `incremental-logs/NonScalar.GeneratedAggregates.R000000R133640.log` (standard three axioms) |
| final aggregate log | `.lake\build\lib\lean\NonScalar\GeneratedAggregates\R000000R133640.olean` (14,632 bytes) |
| final consumer | `final-consumer.log` (`ordinaryRows_all` for all 149155 rows, range 20, conditional rank, standard axioms) |
| E local modules | `e-hgen-port-build.log`, `e-hgen-port-logs/*.log` (selector, zero-free, prime power, OAIERH all `rc=0`) |
| final wrapper | `e-hgen-port-logs/K28RouteEUnconditionalRank.log` (standard three axioms) |
| independent terminal audit | `final-rank-audit.log` (exact signature and standard three axioms) |

The final source checksums are:

```text
K28OrdinaryFinalConsumer.lean   97DB0DC5106E63A2165962CDCF1B843CA985FDF7FFAF86CF7810CC302DFD93AE
K28RouteEUnconditionalRank.lean E75971A74BDDD286830528DED98665B8949750F6F8122F4584AC954D770086D2
K28OrdinaryRangeTwenty.lean     86389FA4EA0C9B9F415F2DE2F790EEE5E21927EE010FABD5D7C4B21BD3D751BD
```

Environment checksums:

```text
lean-toolchain    098E66771DC0DB1BB11F2EE26D94FDFD4385F6955E3E3F44431AA87A97C1CD96
lake-manifest.json 199DD37F613FC7088CA36BD1FA4BAE4E7DB9798971FA78170F5E6B2271875DDC
```

## Reproducing the terminal check

From a checkout with the generated NonScalar tree present and the listed
OAI/RouteE source closure in place:

The driver scripts named in this section are local, untracked acceptance
scripts; they are not part of the committed delivery. The equivalent direct
commands can be followed without them.

1. Build the 1337 Batches, 1337 BatchIntervals and 149 aggregates with
   `incremental_build.py` in the level order `batches`, `batchintervals`,
   `aggregates1`, `aggregates2`, `final`; `after_batches.ps1` automates this
   with resource-aware worker counts.
2. Compile `proof/K28OrdinaryFinalConsumer.lean` with a 64 GiB cap
   (`after_final_aggregate.ps1`).
3. Compile the four E modules and the final wrapper with
   `build_e_hgen_port.ps1` (the waiter `after_final_consumer.ps1` does this
   automatically after the consumer succeeds).
4. Run the final audit:

   ```powershell
   lake env lean -M 65536 -j 1 research\elkies28-rank\generation\ordinary-nonscalar-acceptance\final_audit.lean
   ```

The independent audit must print `rank_elkies28`, the exact rank-28 type and
only `[propext, Classical.choice, Quot.sound]`.

## What is not in the delivery

- `.olean` and `.ilean` files; `.lake` build directories and caches.
- The generated `proof/NonScalar` tree (external `origin/main` prerequisite).
- All build logs (including small audit logs), resource traces, generated
  `*.log` files and the driver/audit scripts. They remain local, untracked
  files and are not committed; only documentation is committed.
- The 3 pre-existing modified replay JSON files and other agents' untracked
  work. They were preserved, not committed.

No remote push or `main` merge was performed.
