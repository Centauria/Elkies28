/-
Audit infrastructure for the K28 project.

`assert_axioms_only foo bar` fails the enclosing build unless each named
declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
Nothing here asserts, assumes or imports any mathematical claim: it only reads
the axiom set that Lean records for an already-elaborated constant.
-/
import Mathlib.Util.AssertNoSorry

open Lean Elab Command

/-- The only axioms permitted for the K28 results. -/
def k28AllowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Succeeds iff every identifier depends only on the three standard axioms. -/
elab "assert_axioms_only" ids:ident* : command => do
  for id in ids do
    let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
    let axs ← Lean.collectAxioms name
    let bad := axs.filter (fun a => !k28AllowedAxioms.contains a)
    if bad.isEmpty then
      logInfo m!"axioms ok: {name} uses {axs.toList}"
    else
      throwError "axioms REJECTED: {name} depends on {bad.toList}"

/-! A self-test of the checker: both standard-axiom facts below must pass. -/
assert_axioms_only propext
assert_axioms_only Classical.choice
