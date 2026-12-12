# Short Kummer-square two-torsion certificate

This component constructs **22 explicit nonzero square roots of fractional
principal ideals** in the actual `K28Cubic.K`, and checks a 22-dimensional finite
character separation on them. The two Dirichlet real-unit coordinates lose at
most four signed unit square classes, so the result is an actual lower bound
`2^20 ∣ NumberField.classNumber K28Cubic.K`.

It is a bounded component, not an exact class-number or global-index result.

## Objects, not assumptions

- `witnesses.txt` is a plain signed decimal source, with header `K28SHORT1 22`.
  Each line stores two or three point indices and five signed integer vectors
  `(z,u,v,a,b)`.
- `verify_short.py` recomputes the integrality coordinates and every
  `u*u = z*v`, `a*z + b*v = 1` identity. It reads the cubic coefficients from
  `K28Cubic.lean`, the integral `eta` coefficients from `K28EtaGenerator.lean`,
  and all 36 actual local-character datums from `K28CheckedCharacterPrimes.lean`.
- `U=(1)` is not assumed. The second identity implies it. The underlying
  integral ideal `(z,u)` gives a true fractional ideal `J` such that
  `(z)=J^2`; the local residue map evaluates the integral generators directly.
- No global unit basis, class number, matrix presentation rank, `hrows/hpi`, or
  ordinary surjectivity is an input. Point indices document provenance only;
  they are not an additional field or ideal hypothesis.
- `generate_lean.py` produces all the numeric quadratic-character certificates.
  Explicit little-endian binary squaring/multiplication tapes replace impossible
  naive enumeration of a billion-element finite field. Zeros use a tiny explicit
  negation rule instead.

The output Lean theorem is
`Elkies28.K28ActualTwoTorsionShort.twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber`.
Its only explicit bound on the class number is the divisibility stated in its
name, together with the associated actual two-rank lower bound.

## Independent signed-cover mechanism

The 22 selected rows use the already generated 36 checked local datums, via
`shortDatum`. A 22-column left dual is included as explicit integer arithmetic
in Lean. The common binary exponent vector represents two nonzero ring-unit
values rather than two separately chosen vectors. All local primes are `1 mod 4`
with a good residue, so changing the sign cannot evade nonsquare detection.

The signed Dirichlet embedding has two free coordinates. Thus an arbitrary
configuration of the two signs of the two unit generators has at least one
representative with positive real embedding. Positive real embedding excludes
square class `-1`; the local characters exclude every other possible nonzero
unit square-class quotient. The square-root-closed local carrier reduces a
field-square root to a root in the actual integral ring.

This is why the new module does **not** use a fundamental-unit claim or the
previous equality `u3^110*u4^101`. Such inferences do not follow from signed
separation alone. The generic two-coordinate Dirichlet cover is imported
through `K28ConcreteUnitSquareCover`; the old concrete pair equality and its
triple-cover conclusion are not premises of the new lower bound.

## Files

- `witnesses.txt`: small plain source data, not a generated claim about ideals.
- `verify_short.py`: exact independent integer/polynomial/dual checker.
- `generate_lean.py`: deterministic producer from the plain witness text and
  the real checked datum source; `--check` rejects source drift.
- `replay.py`: one official CPython 3.12 entry point. It runs exact verification,
  regenerates the Lean certificate, audits declarations, runs the real public
  Lake build, and checks the actual theorem and all axioms.
- `RESULT.md`: execution boundary, actual receipts and remaining NOT YETs.

No runtime package manager, fallback shell interpreter, native-decision Lean
shortcut, JSON manifest, generated executable, or giant candidate matrix is used.
All fresh objects and logs are written below a caller-selected `.scratch` path.
The `witnesses.txt` source and generated `proof/K28ActualTwoTorsionShort.lean`
are intentionally the reproducible committed source, not a concealed binary or
a file of assertions tagged as certificate facts.

## Command

From the repository root:

```text
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/ShortTwoTorsion/replay.py --output .scratch/k28-short-two-torsion-replay
```

For fixed source generation alone:

```text
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/ShortTwoTorsion/generate_lean.py --check
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/ShortTwoTorsion/verify_short.py
```

See `RESULT.md` before treating any run as a pass. A successful discovery script,
a failed proof attempt, or a private `.olean` alone is not the public replay.
