# Rank-one closing criterion on the actual NormSel

**Status: independently rebuilt and accepted strong generic/specialized client.
There is still no actual nonzero functional, 26-place proof, localized class
bound, or unconditional rank result.**

## Exact Kummer-image rank computation

`normMu` is the established actual bounded `normRestrictedMu` into `NormSel`.
`kummerImage` is its range as an F2-submodule.  For the normalized curve:

1. `e28Normal_no_two_torsion` transports the proved E(Q)[2]=0 through the exact
   point equivalence from the pinned original model.
2. `ker normMu = 2 E_normal.Point`, in both the Kummer and linear-map/lsmul
   formulations.  This is the known doubled-kernel theorem, not an assumed
   injectivity of point reduction.
3. The quotient-of-kernel/range equivalence and `ModN.natCard_modN` prove
   `Nat.card kummerImage = 2^finrank_Z E_normal.Point`.  The torsion factor
   is exactly one because there is no nonzero E[2].  The proof does not need
   an incorrect generalization over all odd torsion: only the two-torsion
   directional kernel matters here.
4. Its submodule finrank precisely equals `finrank ℤ E_normal.Point`.
   The equality of finranks to the original pinned curve is then provided by
   `Affine.Point.equivVariableChange.toIntLinearEquiv.finrank_eq`, correctly
   oriented; it is not an ordinary-integral/class-group substitution.

All finite-group/FG hypotheses come from the already checked local arithmetic,
factor and finite S approximations; the root-normalized point FG instance uses
the locally proved finite-generation method rather than the upstream sorry.

## The rank-one cut

The generic F2 lemma `finrank_le_28_of_dim_le_29_of_ne_zero_of_le_ker` works as
follows.  If a submodule U in dimV≤29 had dimension at least 29, it would be
all of V.  If it is also in φ.ker, then φ=0, contradicting nonzero φ.  Hence
any U within the kernel is at most 28-dimensional.

At the actual candidate this gives:

```
dimNormSel≤29
φ ≠ 0
∀P, φ(normMu P)=0
⇒ finrank_Z elkies28.Point ≤ 28.
```

Its inputs really concern extra candidate directions, not the rank of old
known points.  Equality with the normalized candidate is via the explicit
variable-change equivalence, not by abusing raw finrank-on-infinite types.
If dimNormSel≤29 is derived from literal 26 and a localized class-rank≤13,
the same actual φ/hkill reduces the original curve's rank bound to 28.  The
equality variant carries the lower bound as an explicit additional parameter,
and is not an unintended unconditional proof of it.

**No φ is constructed.**  A norm functional vanishing in NormSel by definition,
or an off-S valuation vanishing on closed members, cannot serve as the required
nonzero map.  The first suggested input is globalization of p=3, zero-based
selected H row 0 from `LocalNormResidual.json`, with one nonzero witness and
killing normMu on all points.  Even if such a functional is obtained, the other
inputs `T.ncard=26` and the genuine localized g_S≤13 remain separate.  Direct
g_S≤12 remains an alternative independent of this rank-one mechanism.

## Verification

The replay compiles `Elkies28TwoTorsion` into its own artifacts, then the client.
All 9 axiom reports use only propext/Classical.choice/Quot.sound;
`SHA256SUMS.replay` hash checks pass for both sources and both olean outputs.
The first direct execution attempt returned 126 due the source's no-execute-bit
permission, not a Lean failure; the documented `bash build.sh` reproduction
completed.  The final source is `formal/LocalNormRankOne.lean`, with its olean
in `.scratch/descent-export`.  Member report and replay receipts are here.
