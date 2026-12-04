# A conditional exact-small-localization no-go

**Status: kernel-checked finite linear algebra, scoped class-group translation.
No unconditional $g_S\ge13$ or $g_S\le13$, actual gS0 rank data, numerical
rank bound, or OMA.solution.**

## Exact finite component

`formal/LocalizedClassNoGo.lean` proves, for the literal 17-by-20 matrix from
`LocalizedClass/data/PartialLocalization.json`:

* rank 5, from a determinant-one 5-by-5 minor AND the explicit
  `smallDual = rowSelector * submatrix keptRows` factorization;
* right kernel dimension 15;
* a 15-dimensional explicit quotient by the resulting 5-dimensional killed
  subspace;
* `span{x,y,z} = span{x,y}` whenever x+y+z=0;
* every further quotient of ANY 15-dimensional F2 space by such a triple has
  dimension at least 13, never at most 12.

An independent original `verify_small_dual.py` compares all 340 matrix entries
against the JSON, checks the six nonzero row classes/pivots, and computes
fresh dense GF2 rank five and right-nullity 15. The output
`DataAudit.direct.log` is retained. Main module and consumer both compile
cleanly and all ten main axiom reports are the standard three.

## The actual class-group translation and its conditions

The reported application starts with ordinary C=Cl(O_K)/2 and an exact
relation presentation `R=ker pi`.  This is not a hypothesis that the small Lean
linear algebra proves.  It requires, on top of the existing hgen/hA/hk inputs,
both the ordinary class upper bound 20 and the extra elliptic
Brumer–Kramer/rank-28 lower bound 20.  Those imply exactness via the checked
`twoRank_eq_card_sub_rank_iff`.  GRH for generation and the elliptic special case
of Brumer–Kramer are external mathematical inputs here, not new axioms.

With exactness, small quotient has 15 dimensions, provided the correctly
identified residue-degree-two eliminations and class-to-T.integer transport are
also supplied.  Under the separate GP-verified derivative/HNF principal-ideal
relation, the three big ramified classes satisfy r1+r2+r3=0.  Hence their span
w≤2, and the actual full-S quotient has dimension `15-dim w≥13`.

**Consequence:** under these exactness and small-quotient transport hypotheses,
`g_S≤12` is incompatible; searching for three actual independent big classes is
impossible.  This does not say dim w=2, so does not give gS=13 either.  Without
exactness or the prerequisites, the old upper estimate ≤15 is all one has.
The best case for further work therefore needs a rank-one/dim≤29 route, not
automatic gS≤12.  The argument neither constructs these class/span vectors nor
automatically transports current old GP data into the repaired actual factor
S-integers.  Those obligations remain explicit in the source/report.

This is why it is an obstruction to one class-group plan, not a disproof of
rank 28, the original rank-28 assertion being false, class-T.field.meta-B
semantics, a magical OMA.disproof, or a claim that ordinary class group 2-rank
20 has now been determined unconditionally.

See `REPORT.md`, `run_checks.sh`, `Lean.log`, `Consumer.log`, and
`DataAudit.direct.log` for the full scoped report and reconstructed replay.
