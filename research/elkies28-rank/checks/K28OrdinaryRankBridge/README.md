# Literal ordinary K28 semantic/rank bridge

For a supplied family `Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K)`, this
package defines the ordinary `classGroupMk` classes, integral `ordinaryPi` and
its direct mod-two counterpart, and uses the literal signed
`FullData.A : Matrix (Fin 149155) (Fin 92638) ℤ`.

It proves integral-to-F2 row semantics, surjectivity iff actual
`F2Duality.twoSpan = top`, equality of the reduced-row lattice with the stored
matrix's row span, and the conditional inference integral surjectivity plus
integral row-kernel exactness gives induced F2 kernel exactness. With actual
all-row relations alone it proves `finrank (range ordinaryPiModTwo) ≤ 20`,
using the accepted lower rank bound 92618, not rank equality.

This is not a construction of the full retained prime family, all-row proof,
retained-generation theorem, class-number computation or integral-kernel proof.
The range bound does not become a whole-class-group bound without a separate
generation/surjectivity proof. Mod-two statements are not integer-kernel
statements. The remote `dim W=2` task is untouched.

The single module freshens replayed under pinned Lean 4.36.0, `-j1` and external
fd-9 `flock`, with exact cache/source dependency hashes. All 12 axiom reports
(11 new declarations plus the accepted matrix endpoint) are standard-only.
Adopted raw-matrix and BDF caches are not freshly rebuilt here. Use a fresh
`REPLAY_OUT` for `bash replay.sh`.
