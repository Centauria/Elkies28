# A bounded primitive relation on the actual signed K28 matrix

## What is implemented

`proof/K28PrimitiveModularSupport.lean` validates a list of direct packed-row
incidences modulo an arbitrary natural modulus. Each term carries a selected
slot, a **raw packed position**, and the sign-coded field. The checker requires
strictly increasing slots, a valid direct position, the correct retained raw
column, a nonzero modular coefficient and a nonzero signed entry.

`proof/K28PrimitiveModP1000000007.lean` is generated from the existing
primitive integer file. It contains every selected coefficient reduced modulo
`p = 1000000007`, packed as two little-endian 30-bit residues per 60-bit word.
A balanced tree indexes those words; giant primitive integers are not unfolded
inside Lean. The modulus, coefficient lookup, pilot data and all public proofs
have signature/axiom audits.
The kernel proves the 30-bit extraction bound; the independent verifier also
checks the stronger `< modulus` condition for every generated coefficient.

The actual pilot is column `7762`, the smallest column having at least two
nonzero modular incidences. Its two terms are:

```text
slot=46509  raw_position=13  field=2
slot=78428  raw_position=0   field=2
```

Both signed entries are `1`; the two nonzero modular coefficients sum to zero.
The right-hand side of this particular column is zero. This is a real,
non-vacuous two-term modular relation, not an empty-support test. It is not by
itself a test of negative matrix signs: the independent full-column pass also
checks all signed entries and nonzero excluded-row entries.

For the selected matrix `B` (all actual `FullData.A` rows except row four), the
primitive data `c,d` satisfy the externally authenticated orientation

```text
sum_i c[i] * B[i,j] = d * FullData.A[4,j].
```

The generated table stores `q[i] = c[i] mod p`. The independent verifier
recomputes all 92638 equations `sum_i q[i] * B[i,j] = (d mod p) * A[4,j]`
modulo `p`, using the current signed `FullData` source, the actual selected-row
identifiers and the retained-column table. It also checks that the two emitted
pilot terms are exactly the complete nonzero modular support of column 7762,
with direct raw positions. The full primitive parser independently checks the
integer Bézout identity and `gcd(d, all c[i]) = 1`.

## Lean versus external scope

The Lean theorem `pilot_modular_relation` is a **bounded two-term sum** over
actual selected rows. The newer `K28PrimitiveModP1000000007Complete.lean`
additionally proves the complete 149154-row modular relation in Lean. Its
nonzero coefficients are checked in 362 blocks over all 92638 columns; the
remaining term vanishes because either the actual matrix entry or the modular
coefficient is zero. This is still only a **modular** relation: the component
does not embed the
integer primitive relation, a determinant, an integer/global index, Smith
factors, odd-primary presentation, ordinary class number, `hrows`, or `hpi`.
There is no theorem here equating a determinant or class number with `2^20`.

The previously committed generic row-addition tape proof is independent. No
actual selected-to-core elimination tape is supplied by this component.

## Reproduction

Use native, unoptimized Python 3.12; no third-party Python packages, `uv`
runtime resolution, shell script or network access is needed. All output and
receipt directories must be private and new.

```text
.venv\Scripts\python.exe research/elkies28-rank/checks/K28GlobalIndex/PrimitiveModular/replay.py `
  --primitive .scratch/k28-index-determinant/real-20261211t2103/primitive-bezout.txt `
  --out .scratch/<new-primitive-modular-replay>
```

The replay:

1. runs `verify.py`, including full source/coefficient authentication and all
   external modular columns;
2. runs `lake build K28PrimitiveModP1000000007`, building the generic support
   dependency as well;
3. directly checks the generated source with `lake env lean -j1`, and likewise
   checks the generic support source;
4. regenerates and directly checks the complete modular source, including all
   362 checked blocks and their independent final assembly;
5. parses every public raw axiom output against
   `{propext, Classical.choice, Quot.sound}`.

Logs, return codes, timestamps and cache boundaries stay in the new private
output directory. The replay records the Python verifier's Windows
high-water memory mark from the live process; it does not claim to measure
Lean peak RSS.

For fresh candidate generation, `generate.py` takes `--primitive`, a new
`--output` Lean file and a new `--private-out` directory. It refuses to
overwrite an existing Lean output. A newly generated file can be compared
with the committed generated source before replacing it. No large primitive
input, private receipt or generated build log is committed.
