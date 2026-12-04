# Formal draft statement review

Review of the seven modules indexed by `../formal/README.md`, independently of the
members' own summaries (Ultramath `smx33yab0`). The agents wrote the proofs; this
review checked the scope of the statements and possible circular use of the target.
The exact sources were compiled and axiom-checked by `verify_draft_collection.py`.

- **Two-torsion (m1 and m4).** The conclusions concern the pinned curve type, not just
  an abstract polynomial. Both definitions are definitionally equal to the pinned
  `elkies28`. These results do not produce `NoZeroSMulDivisors ℤ E.Point`, exclude
  odd torsion, or bound rank; their comments correctly preserve this distinction.
- **Finite saturation (m3).** The only geometric link is `HasLocalModTwoData` or its
  17-functional form. The matrix theorem itself does not mention any actual K3 point.
  The result controls `L ⊓ 2A` and independence of the specified `q`; it does not
  bound rank or constrain points whose doubles lie outside `L`. The integration with
  m1 supplies only the no-two-torsion condition, not the local coordinate data.
- **Class-count and duality (m7).** `2^g ≤ Nat.card C` and the `h < 2^22` consequence
  concern an arbitrary finite abelian group. Specific class-field bounds and
  factor-base generation are genuine hypotheses, not conclusions of the `F₂` duality
  or truncated-sum identities. The `ZMod 4` witness prevents confused use of the
  2-adic valuation of a class number.
- **Parity and pairing (m8).** The essential number parameters are explicitly bound;
  the main numerical implication has no hidden `c`. Evenness of the codimension uses
  the correct radical hypothesis `W = LinearMap.ker B`. Root parity, `r ≤ w`, the
  Brumer–Kramer bound, Selmer identifications and the final bound on `g` remain
  hypotheses. Non-vacuity witnesses are abstract naturals, not curve data.
- **Regulator scale (m6).** The statements are Gram-matrix facts. The documented
  identification of `|det C|` with a lattice index and with a number-field regulator
  is not replaced by an unjustified theorem. The module bounds no class number and
  does not turn an upper bound on a regulator into an analytic $L$-value estimate.
- **Mod-2 rank inequality (m2).** The kernel condition controls genuine modulo-two
  independence; the `{2} ⊂ ℤ` example prevents the invalid inference from ordinary
  independence. The target dimension and basis/splitting requirements remain inputs.
- **Index (m4).** `Bounds.upper` is exactly the original unresolved upper bound.
  `rank_eq_28_of_bounds` consumes it rather than deriving it. The independent
  no-two-torsion proof and exact curve equality were checked; metadata describing
  other drafts was not used as proof evidence.

No occurrence of the target proof or upstream `mordell_weil` is used as an assumption.
The m5 `HeightPairing.lean` experiment was inspected separately by m4 and remains
uncompiled, so no conclusion relies on it. The integration check is a Lean check of
source-level definitional equality and theorem application, not an official target
submission or an independent external semantic certification.

**Outcome:** no statement-scope gap was found in the admitted seven-module draft
collection. Its mathematical inputs remain outstanding exactly as documented.
