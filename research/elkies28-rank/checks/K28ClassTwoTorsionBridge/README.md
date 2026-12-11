# Genuine square ideal classes and ordinary two-torsion

## Scope

`proof/K28ClassTwoTorsionBridge.lean` supplies a Lean connector, **not** an
ordinary class-number computation and not the remaining ideal or independence
arithmetic.  The actual class group is
`Elkies28.K28IntegralKernelObstruction.OrdinaryClassGroup28`.

For units of fractional ideals `J_t` and field units `x_t`, the input
`spanSingleton (x_t) = (J_t)^2` is genuine ideal arithmetic.  The module proves
that the corresponding class is principal exactly when
`x_t ∈ O_K^× (K^×)^2`.  It gives the same criterion for arbitrary finite signed
products, and for the resulting binary family of ordinary classes, including
the identification with the real selected `ordinaryPrime` classes.

The key conditional numerical corollary is:

```text
injective_binaryClassHom ...  →  20 ≤ ClassCount.twoRank OrdinaryClassGroup28
                             →  2^20 ∣ NumberField.classNumber K28Cubic.K
```

Here `...` means the real square-ideal premises, not a new container of facts.
No `hrows`, `hpi`, ordinary generation, BNF, GRH, or approximation to a class
number is assumed.  The existence of the square ideals and the injectivity are
not supplied by this module.

A finite-field character calculation can help prove the required
non-square-class statements, but does **not** by itself produce these ideal
identities, their ordinary-prime class mapping, or true ring-unit lifts.

## Replay

From the repository root, on an ordinary Python 3.12 interpreter:

```text
python -B research/elkies28-rank/checks/K28ClassTwoTorsionBridge/replay.py --output .scratch/my-new-two-torsion-replay
```

There are no Python-package, `uv`, Conda, or shell entrypoint dependencies.
The native dependencies are the pinned Lean 4.36.0/Lake toolchain and the
project's cached Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The single Lean source audit uses one internal thread; the focused Lake target
has a four-thread bound.

The replay selects a new output directory, copies the current public Lean
source into an audit file, compiles it with all declaration signatures and raw
`#print axioms`, checks `assert_axioms_only`, and then runs the registered
`K28ClassTwoTorsionBridge` Lake target.  No cached target `.olean` substitutes
for re-elaborating the source.  Existing imported dependencies are an explicit
cache boundary, not a fresh whole-library compilation.
