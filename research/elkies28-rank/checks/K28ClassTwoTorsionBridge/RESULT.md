# Two-torsion connector: status

## Closed here (conditional connector)

The source `proof/K28ClassTwoTorsionBridge.lean` contains 37 public definitions
and proved theorems.  They concern actual fractional ideals and the true
ordinary class group of `K28Cubic.K`; there is no duplicate `normalized` field,
class group, or target-cardinality input structure.

- `principal_iff_unitTimesFieldSquare_of_spanSingleton_eq_sq`: for
  `(x) = J²`, principality of `J` is equivalent to `x = u·y²`, with `u` an
  actual ring unit and `y` a field unit.
- `family_class_eq_one_iff` and `injective_binaryClassHom_iff`: the corresponding
  finite-product and injectivity criteria.
- `ordinaryPi_binaryExponent_eq_zero_iff`: with explicit square identities and
  explicit identification of each `J_t` with the selected ordinary-prime class,
  the real ordinary map vanishes exactly on the unit-times-field-square fiber.
- `twenty_le_ordinary_twoRank_of_injective`: an injective binary family on the
  actual ordinary class group gives ordinary two-rank at least 20.
- `two_pow_twenty_dvd_classNumber_of_injective`: the same hypothesis gives
  `2^20 ∣ NumberField.classNumber K28Cubic.K`.

The last implication obtains the rank inequality from the linear-map embedding
into `C[2]`, then uses the existing finite-class-group divisibility theorem.
It is a lower divisor, **not** a class-number equality, an upper bound, or an
identification of the true class group with `V ⧸ R`.

## Verification and cache boundary

The root-independent source compilation and complete 37-declaration audit
finished with exit code 0, UTC `2026-12-11T15:20:27.391612Z` to
`2026-12-11T15:20:43.405686Z`.  Raw receipt (not committed):

- `.scratch/k28-main-two-torsion-20261211-145246-861/public-bridge.stdout.txt`
- `.scratch/k28-main-two-torsion-20261211-145246-861/public-bridge.stderr.txt`

The raw `#print axioms` outputs and `assert_axioms_only` accept only
`{propext, Classical.choice, Quot.sound}`.  No `sorry`, `admit`,
`native_decide`, `opaque`, `unsafe`, custom axiom, or `implemented_by` is used.
The single `by decide +revert` merely decides whether a `ZMod 2` element is 0
or 1; there is no full-matrix or large finite computation hidden in Lean.

The public replay itself was also actually run by the root agent:

```text
python -B research/elkies28-rank/checks/K28ClassTwoTorsionBridge/replay.py --output .scratch/k28-two-torsion-bridge-public-20261211-153159-226
```

Its outer exit code is 0, UTC `2026-12-11T15:31:59.387965Z` to
`2026-12-11T15:33:31.381188Z`.  This is not the earlier private audit's
completion claim reused as a receipt.  It reports 37 source declarations, full
strict axiom checking, then successful `lake build K28ClassTwoTorsionBridge`.
The source compiler's measured direct-child peak is 12.078125 MiB.  The Lake
launcher's peak is 11.94921875 MiB; these reported direct-child measurements
are not a claimed peak for every descendant process or the whole machine.

- `.scratch/k28-two-torsion-bridge-public-20261211-153159-226/01-source-audit.stdout.txt`
- `.scratch/k28-two-torsion-bridge-public-20261211-153159-226/01-source-audit.stdout.txt.stderr.txt`
- `.scratch/k28-two-torsion-bridge-public-20261211-153159-226/02-focused-module-build.stdout.txt`
- `.scratch/k28-two-torsion-bridge-public-20261211-153159-226/02-focused-module-build.stdout.txt.stderr.txt`

Both stderr receipts are empty.  The Lake terminal line is
`Build completed successfully (21963 jobs).`  This target has a large dependency
graph.  That figure includes replayed cached dependency activities; it must not
be represented as 21963 fresh proof compilations, or confused with the aborted
unbounded consumer audit.  Imports use the existing pinned cache, not a cold
whole-project or whole-Mathlib rebuild.

## NOT YET, and why this does not close the requested red node

Finite-character evidence at twelve split primes gives rank 20 modulo the two
explicit unit character images.  That computation is not accepted here as the
ordinary-class injectivity theorem.  Still required are:

1. exact full-prime-branch principal-ideal data for the twenty field elements,
   including root labels, ramified/index branches and exceptional primes;
2. exact `J_t` square identities and mapping to actual selected ordinary primes;
3. genuine ring-unit lifts and the unit-times-field-square separation needed
   for injectivity of the binary family.

Consequently no unconditional value of
`NumberField.classNumber K28Cubic.K` is claimed, and no undocumented ordinary
`hrows`/`hpi` proof is imported.  The separate global-index/odd-primary work
and its final kernel connector remain separate.  The red proof-flow nodes and
ledger are not marked closed by this conditional connector.
