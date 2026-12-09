# Elkies28

Research toward the exact Lean 4 target from
`FormalConjectures.Wikipedia.EllipticCurveRank`:

```lean
theorem rank_elkies28 : finrank ℤ elkies28.Point = 28
```

**Overall status: unresolved.** No proof of the exact `rank = 28` target or its
negation has been produced. The lower bound was independently checked both by
Lean and by an exact finite-field certificate in the historical research tree.
The known upper-bound proof (Klagsbrun–Sherman–Weigandt,
[arXiv:1606.07178](https://arxiv.org/abs/1606.07178)) depends on GRH, so it does
not settle the unconditional statement above.

The current project combines the completed supporting result `dim W = 2`
with the integrated arithmetic sources described below. **Neither the local
result nor the integration is a proof of `rank_elkies28`.** The overall project
goal remains the exact rank theorem.

## Completed supporting result: `dim W = 2`

For the three actual large ramified prime ideals of K28, let `W` be the span of
their classes in the real localized class group modulo two. The theorem
[`Elkies28.K28Final.dimW_eq_two`](proof/K28FinalDimTwo.lean) states:

```lean
theorem Elkies28.K28Final.dimW_eq_two :
  Module.finrank (ZMod 2) largeRamifiedW = 2
```

Two genuine Kummer/class-character additive functionals are constructed in
[`proof/K28ActualFunctionals.lean`](proof/K28ActualFunctionals.lean). Their
values on the three real classes, in the order `(20650099, P1, P2)`, are proved
in [`proof/K28FinalDimTwo.lean`](proof/K28FinalDimTwo.lean):

```lean
chi110_actual_eval : ∀ i,
  chi110_actualFunctional (largeRamifiedClass i) = ![1, 0, 1] i

chi101_actual_eval : ∀ i,
  chi101_actualFunctional (largeRamifiedClass i) = ![1, 1, 0] i
```

[`proof/K28Audit/Independence.lean`](proof/K28Audit/Independence.lean) combines
the two functionals into a map from `W` to `F₂ × F₂`, proves that map surjective
from the concrete evaluations, and obtains `2 ≤ finrank W`. Together with the
already proved upper bound `finrank_largeRamifiedW_le_two`, this gives the strict
equality. No exact class-group presentation, class-group generation hypothesis,
`dim W = 2` assumption, or additional axiom is used as an input.

This is one ingredient in the wider descent/class-group analysis. It does not
by itself prove the rank-28 theorem or close the entire remaining upper bound.

## Current repository layout

- `proof/`: 9,632 Lean source modules in the current project source closure,
  including the supporting result, its audit, and the integrated arithmetic
  sources. This is a source count, not a count of freshly rebuilt modules.
- `proof/K28Audit/`: focused audit modules for the real objects, Kummer inputs,
  Frobenius evaluations, independence, and the final equality.
- `lakefile.toml`: the root Lake configuration; the `K28Proof` library uses
  `proof` as its source directory.
- `lake-manifest.json`, `lean-toolchain`: dependency and Lean toolchain pins.
- `docs/`: build, dependency, source-closure, and axiom documentation for the
  current checkpoint.

The old exploratory proofs, replay scaffolding, caches, logs, and research
notes were removed from the current working tree during the checkpoint cleanup.
They remain available in Git history; their removal does not change the overall
research objective.

## Building and auditing the current checkpoint

The current checkpoint uses Lean 4.36 and Lake. The mathlib revision is fixed by
`lake-manifest.json`:

```bash
lake exe cache get
lake build K28Audit.All
```

Individual parts can also be checked independently:

```bash
lake build K28Audit.Core
lake build K28Audit.CharacterInputs
lake build K28Audit.Frobenius
lake build K28Audit.Independence
lake build K28Audit.DimTwo
lake build K28FinalDimTwo
```

`K28Audit.All` uses `assert_axioms_only` to reject any dependency outside:

```text
propext, Classical.choice, Quot.sound
```

The `#print sig` and `#print axioms` commands in the proof and audit modules
provide expanded signatures and axiom reports. Build artifacts and local logs
are not committed to Git.

These commands verify the `dim W = 2` checkpoint only. They are not a successful
build of the still-open `rank_elkies28` theorem.

## Historical research record

Before the checkpoint cleanup, the root README indexed the broader research
program in `research/elkies28-rank/`. The pre-restructuring README and its
research tree can be inspected at commit `e4b8f17`:

- `problem.md`: exact target and success conditions;
- `proof.md`: remaining obstruction and completed checks;
- `exploration-addendum.md`: reductions, K3/geometric certificates, parity and
  odd-prime results;
- `notes.md`: literature search and mathematical obstruction;
- `checks/StatementAudit.lean`: focused curve and statement audit;
- `checks/LowerBoundLocal.lean`: historical rigorous lower-bound certificate;
- `checks/F2Independence.sage` and `checks/F2Independence.txt`: independent exact
  `F₂` certificate for the 28 published points;
- `formal/README.md`: index of standalone reductions and their hypotheses.

For example:

```bash
git show e4b8f17:research/elkies28-rank/problem.md
git show e4b8f17:research/elkies28-rank/proof.md
git show e4b8f17:research/elkies28-rank/formal/README.md
```

Those historical audits are evidence about particular components, not a proof
of the exact rank target. Completing `rank_elkies28` remains the objective of
this project.


## Project source and integration status

The project incorporates the previously independently validated arithmetic
migration. It keeps the `rank_elkies28` objective separate from the `dim W = 2`
supporting result; it does not turn the migration or an `assert_axioms_only`
checkpoint into a proof of rank 28.

The integrated arithmetic layer adds the actual ordinary prime family and map,
finite sparse relation/valuation data, main-compatible class-field and analysis
libraries, and bounded local components. Public entrypoints are
`proof/K28Arithmetic.lean` and `proof/K28Arithmetic/Audit.lean`. The expanded
Lake registry uses `globs` for the full import closure while preserving
`defaultTargets = ["K28Audit.All"]`.

Notable interface changes in `LowerBoundLocal` are the existing migrated versions
of `Matrix.det_blockDiagonal'`, `FractionalIdeal.toPrincipalIdeal_eq_one_iff`,
`ClassGroup.mk_eq_one_iff_exists`, `ClassGroup.mk_toPrincipalIdeal`,
`IsDedekindDomain.HeightOneSpectrum.classGroupMk` and its `comapOfNeBot` family.
Full elaborated-signature reviews found the old specialized mathematical
conclusions to survive, but some implicit-binder and universe orders differ.
The migrated projection keeps `simp` while not preserving the old-local inferred
`defeq` and `backward_defeq` attributes. These changes must not be interpreted as
a guarantee of source-level API identity.

The actual root `K28Arithmetic.Audit` subsequently completed with RC0 on
37,513 Lake jobs. The independent private replay also passed full `K28Arithmetic`
and `K28Arithmetic/Audit`, the eight bounded arithmetic audit assertions, and
221 standard-only axiom reports. See
[the current proof flow and its scope](docs/PROOF_FLOW.md); that root
integration is a migration-engineering result, not a rank proof. The still-missing
arithmetic inputs are not hidden
behind migrated definitions: remaining non-scalar row certificates, genuine
ordinary generation and saturation, exact integral kernel, actual class number,
and final Selmer/descent assembly remain work in progress.

See `research/elkies28-rank/checks/ArithmeticIntegration/ARITHMETIC_BATCH15-VERIFICATION.json`,
`docs/PROJECT_MIGRATION.md`, `docs/PROOF_PATH.md`, and
`research/elkies28-rank/checks/IdealBasicCollisionCensus/VERIFICATION.md`.
Only source files and documentation are integrated here; local Lean logs,
`.olean` files, native IR, replay scratch directories and caches are not.
