# Elkies28

**Status: solved and verified.** The exact rank-28 theorem is proved
unconditionally. The release was independently verified on 2026-12-16 by a
clean checkout build of commit `77dd509763a7c3b1770b0c15778c83806676d1c7`:
`lake build K28Audit.Rank28` completed 46,781 jobs with exit code 0, and a
fresh kernel audit reported exactly `[propext, Classical.choice, Quot.sound]`
for `rank_elkies28` and its principal inputs. No earlier "unresolved" status
applies to this release.

Unconditional formal proof that the Elkies curve of rank 28 has rank exactly
28 over `ℚ`:

```lean
theorem rank_elkies28 :
    Module.finrank ℤ
      EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28
```

The theorem is the global root declaration in
[`proof/K28RouteEUnconditionalRank.lean`](proof/K28RouteEUnconditionalRank.lean).
It is not a declaration inside the namespace `K28RouteEUnconditionalRank`.
The curve is the project's original `elkies28` defined in
[`proof/LowerBoundLocal.lean`](proof/LowerBoundLocal.lean); the statement uses
the original group of rational points

```lean
EllipticCurveRank.WeierstrassCurve.elkies28.Point
```

## What is proved

The final proof combines two independently checked developments.

1. **Ordinary non-scalar relation tree.** The complete ordinary row relations
   in the non-scalar interval `[0, 133640)` are supplied by the generated tree
   under `proof/NonScalar/`, checked together with the scalar tail to give

   ```lean
   Elkies28.K28OrdinaryFinalConsumer.ordinaryRows_all
       (i : Fin 149155) :
     K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0
   ```

   The same aggregate supplies the ordinary mod-two image calculation

   ```lean
   Elkies28.K28OrdinaryFinalConsumer.ordinaryRange_finrank_eq_twenty :
     Module.finrank (ZMod 2)
       (LinearMap.range (ordinaryPiModTwo ordinaryPrime)) = 20
   ```

   These declarations are unconditional: no ordinary class-number,
   class-group presentation, or index hypothesis remains.

2. **Route E generation.** The retained-prime coverage and analytic assembly
   prove the actual ordinary mod-two map is surjective:

   ```lean
   Elkies28.RouteE.hgen_routeE_unconditional :
     Function.Surjective
       (K28OrdinarySemanticCompat.ordinaryPiModTwo
         K28OrdinaryPresentation.ordinaryPrime)
   ```

   The analytic input is the Extended Riemann Hypothesis theorem for Dedekind
   zeta functions formalized in `proof/OAI/`. The declaration
   `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine` is a
   Lean-proved theorem in this repository. ERH is therefore **not** an axiom,
   an extra hypothesis, or an unproved assumption of the rank theorem.
   `proof/RouteE/OAIERH.lean` packages that theorem into the
   `EntireERHWitness` consumed by the Route E analytic bridge.

The final consumer then applies the rank-generation theorem to the all-rows
result and the mod-two surjectivity result. The theorem has no remaining
mathematical hypotheses.

## What is not claimed

This release proves the rank theorem and the ordinary mod-two inputs listed
above. It does **not** claim the complete ordinary class-number problem: the
exact ordinary class-group presentation, its class number, the full
odd-primary presentation, and any global index certificate are separate
questions and are not consequences of `rank_elkies28`. It also does not include
E's later stronger integer-generation development (commit
`b3453eeba9986b3a3af8f2558e69d0721397d759`); that is additional work and is not
needed for this rank release.

## Public audit

The public audit entry point is
[`proof/K28Audit/Rank28.lean`](proof/K28Audit/Rank28.lean). It checks the exact
type of `rank_elkies28`, prints its full signature and axiom report, and runs
`assert_axioms_only` on it. It also audits the three principal inputs above.
The allowed axiom set is exactly

```text
propext, Classical.choice, Quot.sound
```

The older `proof/K28Audit/All.lean` remains the audit of the historical
`dim W = 2` result. It is not the audit of the final rank theorem.

Build and check the release with:

```bash
lake exe cache get
lake build K28Audit.Rank28
```

`K28Audit.Rank28` is registered in `lakefile.toml` and is also the default
target. The build fails if any audited declaration depends on an axiom outside
the allowed set. The target dependency closure is 14,266 Lean modules, so a
clean build is large; see [docs/BUILD.md](docs/BUILD.md) for resource planning.
Build products and caches are never committed.

## Toolchain and sources

- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Pinned by `lean-toolchain` and `lake-manifest.json`; do not run `lake update`.

The repository keeps these source sets:

- `proof/NonScalar/`: the complete 3,268-file ordinary non-scalar source tree
  from `origin/main` (1,337 Batches, 1,337 BatchIntervals, 93 Blocks, 149
  Aggregates, plus support data). It is authoritative and is not regenerated.
- `proof/OAI/`: 1,080 Lean files from the OpenAI ERH formalization, together
  with `LICENSE-OpenAI`. The port is from E commit
  `94d1bd37f2d0009974b86ad7dda66956ed1db2c6`, which records OpenAI upstream
  commit `0a7d702ba75db81ba09de7600adeefcd637588c1`.
- `proof/RouteE/`: the 549-file Route E port from the same E commit.
- The B-delivered root modules for the localized/ordinary development, the ten
  A algebraic components adopted into the rank closure, the three BDF cutoff
  updates, and the `RawKummer` import fix.

There are 14,582 tracked Lean source files in `proof/`; 14,266 of them are in
the closure of the public audit. Exact counts and provenance are recorded in
[docs/SOURCE_CLOSURE.md](docs/SOURCE_CLOSURE.md) and
[docs/THIRD_PARTY.md](docs/THIRD_PARTY.md).

## Repository layout

- `proof/`: all Lean sources; the `K28Proof` library uses this as `srcDir`.
- `proof/K28Audit/Rank28.lean`: final rank-28 audit.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: pinned build.
- `docs/BUILD.md`: build and resource guidance.
- `docs/AUDIT_REPORT.md`: integration audit and acceptance design.
- `docs/THIRD_PARTY.md`: upstream mathematics and licensing.
- `docs/PROOF_FLOW.md` and `docs/PROOF_FLOW.mmd`: final proof dependency map.
- `docs/PROOF_PATH.md`: proof path and scope.
- Historical research material remains in `research/` and Git history; old
  status notes for the `dim W = 2` checkpoint are retained only as history.
