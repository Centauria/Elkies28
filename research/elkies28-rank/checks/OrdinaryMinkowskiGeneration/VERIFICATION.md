# Coordinator verification: OrdinaryMinkowskiGeneration

Accepted in the strictly limited scope above from `smxb9nm13/m2`. Source was
copied into `.scratch/elkies28-smxb9nm13-m2-review/` and compared byte-for-byte
to member SHA-256 `20db25efa5df0af74772ab12a3da14adb41c5a5a1c35a723799bd20bdbdd3a7b`.
The installed version removes only final trailing blank lines; mathematical
source content is unchanged. `SOURCE.sha256` records the actually replayed file.

Dependency hashes passed against the genuine BDF/core sources and oleans and
the pinned Mathlib class-number source. Independent replay exited 0 and all
six raw axiom reports contain only `propext`, `Classical.choice`,
`Quot.sound`. The retained declaration has no forbidden additional axiom or
native-decision shortcut.

Checked mathematics:

- `NumberField.exists_ideal_in_class_of_norm_le` is used with its actual real
  Minkowski bound and class objects. Every supporting prime divides the chosen
  integral ideal, so its norm divides the ideal norm and is strictly smaller
  than the floor-plus-one cutoff.
- The accepted `K28BFDCoverage` is a real ideal cofactor construction: residue
  degree two gives an inverse prime-norm class, and residue degree three gives
  a principal ideal. The new equality of actual twoSpans is a transport of equal
  multiplicative closures, including their common doubled-class term.
- K28 at this large cutoff therefore has true ordinary and mod-square generation,
  not an analytic dichotomy or a rank assertion.

NOT YET: retained `Fin 92638` generation/coverage, BDF's small-cutoff analytic
input, all-row production, integral lattice saturation/class number and exact
integral kernel. `replay.sh` emits a new static Receipt only after successful
compilation and axiom parsing; adopted caches are not freshly proved here.
