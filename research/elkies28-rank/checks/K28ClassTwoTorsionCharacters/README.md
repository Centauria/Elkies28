# Conditional modular-character connector

`proof/K28ClassTwoTorsionCharacters.lean` adds a generic bridge over a genuine
Dedekind domain and its fraction field:

1. explicit square equations `(x_t) = J_t²` in the actual fractional-ideal
   group;
2. an explicit cover of algebraic units **modulo squares in the field**; and
3. actual field embeddings into `ZMod p` whose ordinary Mathlib quadratic
   characters separate every nontrivial binary product from every supplied
   unit class.

Together these imply injectivity of the existing `binaryClassHom`. Combining
that injection with the separately proved `K28ClassTwoTorsionBridge` result
would imply ordinary two-rank at least 20 and `2^20` dividing the real ordinary
class number.

## Deliberate bounds

This file does **not** construct any of the three numbered inputs for K28. It
asserts no unit basis, saturation, regulator, discriminant, ideal factorization,
class-group generation, or numerical class number. Its unit-cover proposition
is stated explicitly: a product of the unknown unit and the binary combination
of supplied units is a square **in the field**. No unknown ring unit is dropped
as though it were a square.

For generic-J square ideals this does not identify `J_t` with the retained
ordinary selector classes. Such an identification is only needed for the
separate ordinary-Pi compatibility theorem, not for the generic injective
family conclusion.

Field embeddings and their values on the actual raw elements remain required;
a residue computed by an external program is not silently converted into a
Lean `RingHom`. Conversely, the finite character component establishes only
square-class evidence, never a class-group equality.

## Replay

On the pinned project, with Lean/Lake and ordinary CPython 3.12 in `PATH`:

```text
python -B research/elkies28-rank/checks/K28ClassTwoTorsionCharacters/replay.py --output .scratch/k28-class-character-replay-NEW
```

There is no uv invocation, Bash/PowerShell entry point, third-party Python
package, PARI calculation, BNF candidate, GRH assumption, or mandatory M4RI.
The real Lean source is elaborated with raw `#print sig`, `#print axioms`, and
the repository's `assert_axioms_only` whitelist. The registered focused module
and its existing ideal-square consumer are then built. Imports use the pinned
cache; this is not a cold whole-project or Mathlib replay. The output directory
must be new and is private runtime output, not a Git deliverable.
