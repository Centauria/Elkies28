# Primitive two-unit plane and exact logarithmic bounds

This component improves the two existing genuine K28 unit relations produced by
`UnitSaturation`. It does **not** produce a fundamental system, the true
regulator, the exact class number, or ordinary generation.

## Exact arithmetic

The two supplied `K28ROWORDER2` files have common row denominator `d3`, with
`d4 = 3*d3`, `gcd(d3,30030)=1`, and 9954 compressed coefficient pairs modulo
`3*d3`. If `b4` denotes a coefficient modulo `3*d3`, the original pair is
`(a,b4/3)`.

`reduce_plane.py` chooses an integer, Gauss-reduced basis for
`(0,d3),(1,-t)`, where `a(0) = t*b4(0) mod d3`. It writes **E**, a four-number
integer change of generators, and two new rows `Y`. The exact identity is
`W = E Y`, with `det(E)=d3`; the producer's slope and division decisions are not
trusted by the independent checker.

`check_plane.py` reads both original certificates and E. It checks every pair,
the gcd of the two by two minors, and the complete reverse signed row-addition
tape. Its secondary primitive-plane check uses pivots from the new rows. It
then checks both expanded integer weight vectors against all 92638 columns of
a supplied sparse signed matrix.

`log_bounds.py` recomputes every one of the 149155 norm identities, isolates all
three real cubic roots with rational arithmetic, and encloses the two real
logarithmic embeddings by exact outward-rounded dyadic intervals. Its bounds
are for the logarithmic determinant **of this subgroup**, which equals the
unknown positive full-unit index times the true regulator. A subgroup
regulator is consequently an upper, not lower, bound on the true regulator.

The scripts disable optimized execution because all certificate checks are
integral assertions. They require direct CPython 3.12 and only its standard
library; no Python package, native M4RI, BNF result, floating-point regulator,
or GRH assumption is used.

## Replay

Supply the reviewed input directory containing `RelationInput.txt`,
`v2minor.ids`, `inact64.ops`, `dixon-extra3-windows.cert`, and
`dixon-extra4-full.cert`. From the repository root:

```text
python research/elkies28-rank/checks/K28ActualClassNumber/UnitPlane/replay.py --data <input-directory> --output <new-private-output-directory>
```

The default replay freshly exports `FullData.A` using
`K28GlobalIndex/ExportSigned.lean`, decodes it with `source_matrix.py`, and
byte-for-entry compares the exported and independently decoded sparse matrices
before using them. It writes fresh `plane.cert`, `weights.hex`, and
`dyadic.txt` in the requested new output directory. The independent checker
does not reuse the earlier compressed-relation result or the producer's
arithmetic decisions.

Each subprocess receipt records command, start/end UTC, exit code and Windows
peak RSS. The root replay prints the important numeric bounds and rejects
nonempty stderr or missing completion lines. The large private input corpus
and generated weights are not committed.

## NOT YET

Primitivity in the ambient two-coordinate **weight lattice** is not saturation
in the full number-field unit lattice. The computed index interval still
leaves an enormously large unknown full-unit index. No analytic residue bound
converts this subgroup determinant into a true-regulator lower bound. In
particular, there is no assertion `classNumber K28Cubic.K = 2^20`, no full
odd-primary unit or class presentation in this component, and no new
`hrows/hpi` integer-kernel exactness result.
