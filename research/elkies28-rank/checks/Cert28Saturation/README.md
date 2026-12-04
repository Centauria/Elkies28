# Literal 28-point half-saturation from the existing exact certificate

**Status: independently rebuilt actual Lean statement.  This certifies an
explicit free, mod-2-saturated lattice; not an upper rank theorem or whole-group
identification.**

`formal/Cert28Saturation.lean` starts from the already independently verified
`cert28_valid` in `LowerBoundLocal`, not floating height assumptions.  It packages
actual local additive characters and the invertible F2 matrix:

* doubling relations cannot have odd coefficients, because invertibility forces
  every coefficient to vanish modulo 2;
* old coefficient-descent/no-two-torsion lemmas prove `LinearIndependent ℤ` of the
  corresponding short-model point family;
* no outside element R has R+R in this generated lattice.  The entry
  `doubleTop`/`doubleSub` gives the precise submodule double-index intersection;
* toShortChange and its point-additive equivalence transport this to an actual
  long model, with literal `originalCurve.toAffine = pinned elkies28`.

The key `Fintype.linearIndependent_iff` use proves integral independence in Z,
not just an F2 statement.  The saturated family q has cardinal 28 (not a claim
of infinite or higher rank).  The script replays proof of variable-change
specification through finite coefficient equivalence, preserving both lattice
span-coefficient expressions and injectivity in both directions.

It is a rigorous additional structural component.  It does **not** show every
Mordell–Weil point belongs to q, give an upper bound, perform saturation at all
odd primes or certify the complete E(Q), since a larger saturated ambient lattice
could still have other ranks.  Existing rank lower bounds still don't become
class/Selmer upper estimates.  Critically torsion certificate cert28.t=0 is only
used to rule out other halves in this lattice, carefully typeset to guard latent
rational 2-torsion, not to claim the entire MW structure.

The complete replay rebuilds `Elkies28F2HalfSaturation_M3`, then
`Cert28Saturation`, and independently imports/prints its literal pinned theorem
`cert28_elkies28_half_saturated_free`.  All five principal axiom reports match
`propext`, `Classical.choice`, and `Quot.sound`.  Source hashes pass against the
lower-bound and draft-support files.  The output q is a literal point family as
printed, not an example inferred from an abstract rank adaptation.

Expected use: downstream arguments requiring the actual 28-dimensional free
lattice modulo two.  Any numerical NormSel/gS/prime-fibre
argument is separate and unaffected.
