# K28 raw residue characters and unit square-class cover

## What is actually formalized

- `proof/K28DatumRawResidue.lean` identifies the genuine height-one-spectrum local-unit carrier and residue character of the literal raw element `a+b*rawAlpha`; `rawAlpha=-(theta+k)/c1`, with **no additional `/dn`**.
- Its source-root condition is `a+b*d.rawRoot ≠ 0`. The literal ring map evaluates `scaledRaw` and then the raw field element through the canonical valuation-unit group. It is **not** an impossible ring homomorphism from the characteristic-zero field `K` to a finite field. Negative signed exponents are handled in the local-unit carrier.
- `proof/K28UnitSquareCover.lean` proves a unit square-class cover using Dirichlet's actual fundamental system, with the sign/torsion coordinate kept separate. It does not call an arbitrary pair of units fundamental.
- `proof/K28RealUnitSquareCover.lean` proves K28 has Dirichlet unit rank two, torsion units `±1`, and an unconditional cover for the actual signed fundamental-system family. Its supplied-pair bridge has the explicit input `freeUnitSquareClassSpan`; that is not discharged.
- `proof/K28ConcreteUnitSquareCover.lean` proves `K28_neg_one_not_isSquare` from an actual real embedding. Its supplied-pair result covers `(-1,u₀,u₁)` if all seven nonzero signed binary products are independent modulo field squares. This is a stronger input than the three unsigned products: the four unsigned classes alone cannot rule out a class containing `-1`. The proof compares that eight-class cover with Dirichlet's cover using a finite bijection; the supplied pair is not assumed fundamental.

These are source-level proof/interface results. They do not silently treat external PARI/GP data as kernel facts.

## Direct replay

Run from the repository root, with ordinary CPython 3.12 and the pinned Lake/Lean installation:

```text
python -B research/elkies28-rank/checks/K28RawResidueUnits/replay.py --output <new-private-output-directory>
```

No UV invocation, Bash script, Python package, PARI computation or network fetch is needed by this wrapper. It requires only the existing repository, standard Python, and the existing native Lake/Lean dependencies.

The wrapper re-elaborates all four new `.lean` sources into the new private `build/` directory, with one Lean worker at a time. It extracts public declarations under their actual nested namespaces, inserts `#print sig`, raw `#print axioms`, and `assert_axioms_only`, then checks the focused Lake consumers. Private declarations are still compiled as part of their modules but are excluded from the external print list because Lean hashes their identifiers. Private logs and JSON receipts are written only to the selected output directory; do not commit those artifacts.

`--lake-root <path>` optionally supplies a separately validated imported library. It never replaces compilation of these four sources and does not mean that a cold replay of all their imported proof leaves was rerun.

## Boundary / NOT YET

1. **The literal `u3`/`u4` ring-unit objects and their `freeUnitSquareClassSpan` proof are not supplied.** A raw field unit is not automatically an integer-ring unit; the GP unit component must not be confused with this remaining kernel-level datum.
2. This produces no integer unit index, full unit basis or regulator, and no saturation assertion beyond the separately checked square-class cover logic.
3. No actual numeric square-ideal family or quadratic-character separation assumption is instantiated here. The sparse ideal and finite-character components are separate inputs.
4. No genuine ordinary classNumber equality, unconditional `Nat.card (V ⧸ R)`, ordinary generation, `hrows/hpi`, or kernel equality is claimed.

See [RESULT.md](RESULT.md) for the independently replayed source version and cache boundary.
