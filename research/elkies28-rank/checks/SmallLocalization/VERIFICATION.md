# Small localization: real residue-degree-two elimination and two-rank transport

**Scope:** actual normalized-factor decompositions over 7, 11, 13 and their
consequences for the literal localized class groups; not $g_{S_0}=15$, dim W=2,
BDF generation or the final rank result.

`K28SmallResidueFactor.lean` is the corrected adoption: the transport now uses a
single RingHom coercion and `Ideal.map_comap_of_surjective`, fixing the earlier
independent replay failure while leaving statements unchanged. No missing theorem
is supplied as a new datatyped hypothesis.

The kernel of each further localization is bottom because each degree-two class is
the inverse of a degree-one class already killed. Consequently the induced class
map is bijective; `twoRank_eq_of_addEquiv` transfers its two-torsion rank on the
actual normalized-factor integers. The final `smallPlaces_sdiff_classTorsionRank2`
is therefore a real localized statement, not merely ordinary-class `twoSpan`.

`smallBadPlaces` and its nine-rational-prime support are the same as D2's
`smallPlaces`. The full-bad-place and literal small-subset identities are separately
compiled. No `hgen`, BDF, exactness, target-rank, or generation hypothesis appears.

`replay.sh` compiles nine modules, first the three K28 residue decompositions and the
coercion-corrected factor transport, then five localization/audit modules. It uses
the accepted fixed-67 closure and independently recompiled large-ramified cover as
explicitly named cached dependencies. Lean is pinned 4.36 with a checked 14-entry
path; no ignored proof package is silently substituted in newly compiled modules.

`verification/K28SmallAudit.log` prints eight expanded axiom reports in provenance
`{propext, Classical.choice, Quot.sound}`. `Receipt.sha256` covers immutable inputs
and completed receipts only, not the evolving console stream.
