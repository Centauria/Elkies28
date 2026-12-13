# Rejected leading-coordinate generation experiment

## Exact negative result (not a Lean theorem)

`emit_certificate.py` now removes underscore separators **inside** each Lean
hexadecimal integer, rather than splitting that integer into summands. It then
checks the independent 20-column identity minor from
`proof/K28RightKernelCore.lean` using `FullData.keep`. With that correction,
the actual restriction of `Nmod` to the **first 20 retained coordinates** has
rank **8**, not 20. See `negative-result.json` for the exact matrix and input
coordinates.

The experiment therefore produced no 20-by-20 inverse. A previously emitted,
uncompiled `proof/K28RestrictedCoordinateGeneration.lean` was identified as
invalid and removed; no production module or Git commit contains it. Its
initial incorrect numerical decoder had made this trial nonsemantic a priori.
Even a valid coefficient-coordinate identity would not by itself imply vanishing
of ordinary class-group characters.

The script is a small external arithmetic check, not a kernel-verified rank
theorem, an ordinary-class independence statement, proof of zero localized
character defect, or ordinary square-generation result.  The open upper-bound
input cannot be inferred from `Nmod` or the ordinary two-torsion lower bound.
