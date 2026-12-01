# Literal layerPlacesAbove adapter: Lean 4.36 result

**Checked result:** the real `layerPlacesAbove` adapter compiles under its
pinned 4.36 environment. **This is not the DKSW annihilation, a unit, ERH, or
an Elkies28 rank proof.**

## Faithful environment

| item | exact revision |
|---|---|
| retained source | `c578e9b1b80b7d649bde82eb8f0ff02d176ae301` |
| Lean | `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| DedekindZetaZeroFree | `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` |

Elan is installed in the project's ordinary home, without changing the default
4.33.1 toolchain. Every check uses explicit
`"$HOME/.elan/bin/elan" run leanprover/lean4:v4.36.0` and no inherited 4.33
`LEAN_PATH`. Lake provides the matching package paths. The source is an exact
archive at `.scratch/dk-sw-layer-36/source`; the original retained checkout is
untouched. `lake update` resolved precisely the locked revisions (only the
manifest package ordering changed), and its hook fetched/decompressed **9,117**
matching Mathlib cache files. The local process receipt is `jmx4rj9jf`.

The real layer build was:

```sh
cd .scratch/dk-sw-layer-36/source
env -u LEAN_PATH "$HOME/.elan/bin/elan" run leanprover/lean4:v4.36.0   lake --fail-fast build   +New.Congruences.FirstOrder.RibetLayerMinus:olean   +New.Congruences.FirstOrder.RitterWeissLayer:olean
```

It completed **30,200 jobs with exit status 0**, in about **2 h 55 min**.
The full process log is `jmx4roscz`; its last 70 lines are in
`BaseModules.tail.log`. At the user's request, its live CPU restriction was
expanded from CPU 0 to all four CPUs without stopping it or dropping artifacts.

A source import traversal from the target modules identifies exactly **467**
project modules: **408 `Lib`, 59 `New`**. All are now built. In particular,

* `RitterWeissLayer.olean`: 3,940,584 bytes;
* `RibetLayerMinus.olean`: 835,080 bytes (16:58:22 UTC on 2026-12-01).

The last expensive files were `RitterWeissLayerCharacters` (44 s),
`RitterWeissLayerGroup` (43 s), and `RibetLayerMinus` (43 s). The changing Lake
step counter was explicitly not used as the actual source-completion measure.

## Principal checked declarations

`DyadicLayerInstantiation.lean` uses the actual `layerPlacesAbove 2 E b q`,
`RibetLayerGroup 2 E b`, `layerConjugation 2 E b`, `layerBaseAlgebra`, and the
native Galois finite-place action:

1. `primeAct_inv_mem_layerPlacesAbove`, the literal inverse-prime `hT`;
2. `layerConjugation_primeAct_inv_mem_layerPlacesAbove`;
3. `layerConjugation_div_unitAct_mem_smoothUnits`;
4. `layerConjugation_valuation_div_aut_sub_one_lt_one`;
5. `stablePrimes_layerPlacesAbove`.

The smooth-unit statements use **the intended `New.BrumerStark.smoothUnits`**,
not the similarly named `New.smoothUnits` from `Lib`'s ray-class interface.
Every one of these five declarations has only `propext`, `Classical.choice`,
and `Quot.sound` in its axiom report. The unchanged helpers in this directory
contribute another seven clean principal reports (`SmoothUnitQuotient` three,
`ActionIdentity` four): **12 in total**. There are no new proof holes, custom
axioms, `native_decide`, `opaque`, or `unsafe` declarations.

Two nonfatal linter warnings remain: `stablePrimes_layerPlacesAbove` is a
proposition-valued `def` with default semireducibility. These do not affect
its meaning, its axiom list or the kernel's successful elaboration.

## What had to be fixed

1. **Mismatch, not a Lean-source error:** using the old 4.33.1 compiler with
   4.36 source produced the `ramificationIdx` mismatch. Matching all pins fixes
   the boundary without vendor patches.
2. **Subtype tower:** `maximalRealSubfield E` requires native subtype `SMul`
   actions. The pinned `Subfield` tower instances now infer the needed tower;
   no new `Algebra` action is introduced by hand.
3. **Macro collision:** local notation `G` interfered with the named argument
   `primeAct (G := RingAut H)`, even in `#check`. `GAL` is only a local symbol;
   it still expands to exactly `RibetLayerGroup 2 E b`. `ScopeProbe.log`
   records the isolated successful inverse-prime check.
4. **Binder shadowing:** repeat binders caused distinct `b`s in `H`/`G`.
   The upstream section-binder form keeps one shared `b`; it does not remove it
   from the resulting quantified declarations.
5. **Namespace ambiguity:** `smoothUnits` was qualified to the original
   `New.BrumerStark` definition, rather than accepting an unrelated subgroup
   merely because it happens to typecheck.

## Replay from the project root

```sh
research/elkies28-rank/checks/DKSW/Lean36/replay.sh
```

This validates exact dependency revisions, rejects any 4.33 library leak,
checks the **actual `lean` executable inside `lake env`** (recorded in
`actual-lean-env.log`), and requires both actual layer artifacts before
serially rebuilding these three modules with `-R` pointing at this directory.
It exits successfully with
`LEAN36_ADAPTER_OK` only after all 12 recorded axioms are standard and clean.
It makes no `lake clean`, upgrade or dependency replacement. If necessary,
the selected upstream layer-build command above regenerates its base caches.

## Scope and review boundary

The subagent deadline interrupted nothing in the written files or caches.
`ultramath_resume` rejected both a live attempt and the eventual deadline:
the tool accepts only swarm runs interrupted by a **VM restart**, not ordinary
expiration. The work was not replaced with another swarm or claimed as a
resumed one. The coordinator finished these source-local repairs from the
actual compiler diagnostics. No independent post-repair model review is
claimed; the receipt is the successful Lean kernel rebuild and a separate
statement/source audit.

The real hT/congruence/toolchain gap is closed. Normalized Theta/Fitting input,
S2-localized ideal-class/rayNorm transport, away-from-two input, actual unit,
Euler reading, n=1, and the whole DKSW/Elkies goals remain open (ledger 282).
