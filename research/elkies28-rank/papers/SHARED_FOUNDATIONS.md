# Shared Lean foundations across the three papers

This document separates actual source-level sharing from mathematical analogy.
The comparison uses `git ls-files '*.lean'` and ordinary import lines. It does not
mistake generated cache copies for authored sources.

## Measured overlap

| pair | shared direct imports | interpretation |
|---|---:|---|
| Paper 1 ↔ Paper 2 | 0 | No direct import-level sharing in the retained packages. |
| Paper 1 ↔ Paper 3 | 2 | `Mathlib`, `Mathlib.Algebra.Exact.Basic` only. |
| Paper 2 ↔ Paper 3 | 10 | Real shared number-theoretic infrastructure. |

There is no byte-identical Lean source file shared between two of the three
repositories. The ten exact module intersections between Papers 2 and 3 are:

- `Lib.Analytic.AbelianDedekindZeta`, `Lib.General.Groups.ProfiniteCharacters`;
- `Mathlib.RingTheory.TensorProduct.Finite`;
- `New.Congruences.BrumerStark.BurnsSequence`, `.SelmerRemovedPlaces`,
  `.SelmerToClassDual`;
- `New.Congruences.FirstOrder.DyadicSmoothness`, `.LayerClassDuality`,
  `.LayerFieldCM`, `.StickelbergerDepletion`.

Examples of actual consumers are `Lemma31Sequence.lean` in Paper 2 and
`SelmerOrbitDeletion.lean` in Paper 3. Some other shared imports are confined
to source/API probes rather than claimed completed paper theorems; they must not
be promoted to new mathematical results on that basis.

## Mathematical dependency, which is not the same as code reuse

Paper 3 explicitly cites Paper 2 ([11] in its bibliography). In particular its
§2.2 uses Strong Brumer–Stark as a proven external theorem, before the remaining
integral/dyadic argument. Paper 2's fully checked Lemma 3.1 and Lemma 3.9 are
useful components, but they do **not** constitute a formal proof of that Strong-BS
input. Do not turn the citation into a fabricated unconditional Lean implication,
or suppress Paper 3's visible external premise.

All three papers share mathematics around CM fields, number fields, and ordinary
algebraic number theory, but the detailed methods differ: Faltings heights,
quaternionic CM and pseudo-theta series for Paper 1; away-from-two class/Selmer
objects and Fitting/exterior methods for Paper 2; integral Ritter–Weiss, dyadic
normalization and the additional modular/Galois chain for Paper 3. A common word
such as "CM" or a standard Mathlib import is not a reusable paper-level theorem.

## Recommended organization

```text
papers/
  01-yuan-zhang-averaged-colmez/     # Paper-specific geometry and analysis
  02-dasgupta-kakde-brumer-stark/    # Paper-specific away-from-two results
  03-dksw-brumer-stark-z/            # Paper-specific integral refinements
shared-deps/                         # one explicitly pinned source/dependency setup
  common-number-theory/              # Lib and the common New number-theory foundation
  common-brumer-stark/               # Selmer/ray/group-ring/Fitting APIs used by 2 and 3
```

The two `shared-deps` names above are an architectural recommendation, not a
claim that a second copy of every dependency has been created. Keep one pinned
Lean 4.36 checkout with Mathlib, TauCeti and the actual source repository. Do
not hide copies under each paper's `vendor/` and then equate different versions.

### What belongs where

1. `common-number-theory`: stable `Lib` definitions and reusable lemmas that pass
   their own replay, with one canonical file/version owner. The corresponding
   import path stays compatible, or a thin compatibility declaration is shown
   explicitly. Do not change meaning just to simplify paths.
2. `common-brumer-stark`: the common `New.Congruences.BrumerStark` and relevant
   `FirstOrder` modules. Paper 2 has priority for its own away-from-two exact
   sequence and exterior/Fitting results; Paper 3 consumes the common arithmetic
   objects, then keeps dyadic and integral refinements locally.
3. A CM/Colmez library, if and when it is actually reused: Mathlib's CM model,
   Hermitian periods and the geometric abelian-variety substrate belong below
   Paper 1's paper-specific results, but should not be forced into Brumer–Stark
   packages where no source-level need exists.

The mathematical citation from Paper 3 to Paper 2 should remain a documented
external-input dependency until Strong-BS is itself formalized. It is not an
instruction to merge the three proof developments into one namespace or to
claim all papers proved from a few shared algebra lemmas.

Each shared module needs a pinned version, source hash and replay evidence,
with dependency order in a DAG, consistency of carriers and normalization, and
no transitive sorry/native_decide/custom axioms beyond the accepted source
assumptions. Otherwise it remains an external dependency, not a claimed common
Lean proof library.
