# RESULT: joint unit-character cover

## Status

**Conditional generic connector accepted after the lead's own replay.**

The new file is `proof/K28UnitCharacterCover.lean`, and its module is registered
in the existing `lakefile.toml` glob. It introduces no concrete class-number
assertion and does not weaken any existing exact theorem.

The two main theorem arrows are:

- `binaryModularUnitSeparation_of_joint_cover`: a joint local-character image
  cover plus the corresponding separation data separates every nonzero
  binary family class from **every unknown algebraic unit** `v : Rˣ`;
- `injective_binaryClassHom_of_unit_separation`: equations
  `(x_t) = J_t²` in the actual fractional-ideal objects plus this unit
  separation make `binaryClassHom J x h` injective.

The proof's `J` need not be the ordinary-selector prime. Once, and only once,
concrete joint data and actual K28 square-ideal data are supplied, the existing
`two_pow_twenty_dvd_classNumber_of_injective` bridge can use this generic
injection. That concrete instantiation is not supplied by this component.

## Mathematical bounds

The completed connector does not use a complete unit square-class cover, a
fundamental-unit basis, a regulator or BNF. It requires a **joint** character
family with one fixed binary unit combination covering each unknown algebraic
unit's whole family of quadratic-character values. This avoids the circular
choice that would arise if a separate combination were chosen independently
at each local character.

A unit of `Rˣ` cannot be confused with a general `Kˣ` generator. Arbitrary
algebraic units are put in the local carrier by
`LocalResidueCharacter.integral_unit_mem`. If the class is trivial, the
existing square-ideal bridge gives `x_c = v y²` with `v : Rˣ`. The arbitrary
field nonzero `y` is put into the carrier from the membership of `x_c`, `v`,
and `square_root_mem`; the supplied characters then distinguish the two sides.

`PrimeLocalCharacter` bundles a prime number and a genuine local character on
a subgroup of `Kˣ`; it is not an impossible ring homomorphism `K →+* F_p`.
No `/dn` normalization is applied to the literal raw relations, and no global
unit saturation is asserted.

## Independent accepted replay

From `D:\Spaces\Lean\Elkies28`, the lead ran the new public entry directly with
the workspace's ordinary CPython 3.12 interpreter:

```text
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28UnitCharacterCover/replay.py --output .scratch/k28-unit-character-cover-public-20261212-051543-018
```

- Outer start UTC: `2026-12-12T05:15:43.0199460Z`.
- Outer end UTC: `2026-12-12T05:16:54.9210856Z`.
- Outer exit code: **0**.
- Fresh output directory:
  `.scratch/k28-unit-character-cover-public-20261212-051543-018`.
- Terminal text:
  `JOINT_UNIT_CHARACTER_COVER_REPLAY_OK 9 named declarations`.

### Source elaboration

The wrapper enlisted and elaborated all nine named declarations: the new
prime-indexed local-character structure, its local primality instance, five
unit/evaluation/separation definitions, and the two main theorem arrows above. All nine full names are in the caller-owned
private receipt; generated record constructors/projections are not counted as
separate source declarations.

Exact source command, as recorded in `source-records.json`:

```text
lake env lean -j1 -M14000 -s65536 -o OUTPUT/build/K28UnitCharacterCover.olean \
  D:/Spaces/Lean/Elkies28/proof/K28UnitCharacterCover.lean
```

- Source UTC: `2026-12-12T05:15:45.382028Z` to
  `2026-12-12T05:16:03.615089Z`.
- Exit code: **0**. Both `source.stdout.txt` and `source.stderr.txt` are empty.
- The output `.olean` was confirmed present and nonempty.

### Signature and axiom checks

The wrapper generated `Audit.lean` from the parsed declaration names and ran
`lake env lean -j1 -M14000 -s65536` on it.

- Audit UTC: `2026-12-12T05:16:03.616088Z` to
  `2026-12-12T05:16:21.919026Z`.
- Exit code: **0**.
- Raw signatures and axiom lists:
  `.scratch/k28-unit-character-cover-public-20261212-051543-018/Audit.stdout.txt`.
- All nine `assert_axioms_only` messages accept only
  `{propext, Classical.choice, Quot.sound}`; the final one is at
  `Audit.stdout.txt:97-98`. There are no custom axioms, `sorry`,
  `native_decide`, `opaque`, `unsafe` or `implemented_by` declarations.

`PrimeLocalCharacter` itself is an ordinary data structure, not a proof of an
actual class-number proposition. The two main theorem signatures are at
`Audit.stdout.txt:65-81`; in particular `Function.Injective` is shown for the
existing `binaryClassHom`, not for a replacement pseudo-class-group.

### Consumer construction

The wrapper subsequently ran the actual focused consumers:

```text
lake build K28ClassTwoTorsionCharacters K28LocalResidueCharacter K28UnitCharacterCover
```

- UTC: `2026-12-12T05:16:21.919026Z` to `2026-12-12T05:16:54.904417Z`.
- Exit code: **0**.
- `Lake.stdout.txt:2753` reports
  `Built K28UnitCharacterCover (14s)`.
- `Lake.stdout.txt:2758` reports
  `Build completed successfully (21971 jobs)`.

The job count is the cached dependency graph, **not** 21971 fresh proofs. The
new source was separately elaborated as documented above. The ordinary root
uses the pinned Lean `4.36.0` and unchanged Mathlib/lake dependency versions.
No broad `K28Arithmetic.Audit` or whole literal-matrix replay was rerun here.
The small focused Lean wrapper does not produce a meaningful whole-host memory
certificate; no such measurement is claimed.

## Rejected attempts

The first wrapper run used `.scratch/k28-unit-character-cover-public-20261212-051425-780`
and returned **1** before completing elaboration. It had the source diagnostic

```text
error: unexpected token 'omit'; expected 'lemma'
```

because the lint-suppressing command was inserted between its documentation
comment and the declaration. Moving `omit ... in` before the documentation
comment repaired command placement. The earlier locally registered indexed
prime instance makes the `ZMod p` field target well typed. Neither command or
typechecking correction is an arithmetic counterexample or a mathematical
certificate; only the accepted final run above is the receipt for this entry.

## NOT YET

- Construction and verification of the actual K28 finite joint character family
  and its local unit-image cover, including required labels and square-root
  carrier membership.
- Concrete K28 instantiation of the generic square-ideal arrow and the existing
  ordinary-class two-rank/divisibility theorem. The external arithmetic chain
  remains explicitly distinct from such typed instantiation here.
- Exact actual `NumberField.classNumber K28Cubic.K = n`, regulator and
  saturation beyond what separate unit certificates establish.
- The unconditional numeric global index and complete all-odd-primary Lean
  theorem for the literal signed matrix. The modular/interval prerequisites
  remain identified by `K28GlobalIndex` and the determinant pipeline; the
  ongoing integer-determinant computation is not reported as completed here.
- Original ordinary `hrows`/`hpi`, ordinary generation, and the desired final
  kernel-equality connector retaining only those premises.

No proof-flow graph is marked closed by this bounded generic connector.
