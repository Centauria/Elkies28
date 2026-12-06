# Literal integer-kernel criterion and mod-two non-inference

Given every literal `FullData.A` row in the ordinary class-map kernel and
integral surjectivity to the genuine K28 ordinary class group, this package
proves that the integral raw-row lattice equals `ker ordinaryPi` **iff** the
presented quotient cardinality equals the true ordinary class number. The
positive finite class number forces finiteness in this equivalence; a two-rank
or F2-nullity statement is not substituted for that equality.

A second formal one-coordinate countermodel uses rows `[2]` and `[4]` under
the same surjective integer-to-F2 map. Their mod-two matrices and ranks are
identical and both rows lie in the kernel, but one gives the full kernel
`2ℤ` while the other is the strict relation lattice `4ℤ`. Thus even integral
surjectivity and exact F2 data cannot decide integral kernel exactness.

This does not provide actual K28 all-row relations, integral surjectivity,
lattice saturation/SNF, presented index, or the true class number. The remote
`dim W=2` work is not used or touched.

All 11 sources in the adopted dependency closure were freshly compiled from
copied bytes without Elkies-specific olean caches: 42 standard-only axiom
reports, including 9 for the criterion and countermodels. `replay.sh` uses
pinned Lean 4.36.0, `-j1` and external fd-9 `flock`. Note that an independent
replay necessarily changes UTC/git/path-bearing Receipt fields; source and
dependency hashes, raw statuses and axioms are the mathematical audit basis.
