# Ramified representative / closed-group audit

Scope: the m6 report supplies new exact mathematics, not a final Lean global
Kummer functional or a rank upper bound.

`verify_closed_counterexample.py` was independently replayed and passed. For
`h=x^3-2x-5`, its discriminant is -643, g3=2-3 theta^2 and g4=8-3 theta^2
have Norm -643, so alpha=g3*g4 has Norm 643^2. Its reduction gives
alpha=16+45 theta-12 theta^2. The displayed residues at repeated/simple roots,
with residue degree 1 in the square-free-discriminant Kummer-Dedekind setting,
force valuations (1,0),(0,1), hence alpha has (1,1). This is a nonzero square
class, closed outside p and of exact square norm: closedness and square norm
cannot by themselves make ramified valuation zero.

The rational-representative argument was checked at k<0, k=0, k>=1. It uses
the x-root shape (not arbitrary S-units): a positive base-prime valuation would
otherwise force odd Norm valuation in an (e,f)=(2,1),(1,1) fibre. Actual
normalized coordinates give x-a=(3/4)(beta-t) and the normalized cubic's
p-unit relation to h(t), with the y^2 relation therefore forcing even ramified
valuation at 20650099. The raw derivative valuations (1,0) and the ramified
scalar norm valuation give an odd normalized-derivative valuation. The report
keeps the existing +1-library-lemma adapter/odd-value work as a separate
remaining input; it doesn't assert that adapter, actual normalized-factor
transport, or a full nonzero phi has already compiled.

`CheckpointAudit.lean` was replayed: ncard=26, dimNormSel<=16+g_S, g_S>=12,
and the conditional original equality if hg<=12, all with only propext,
Classical.choice, Quot.sound. Fresh import elapsed 2.34s. A different member's
background Lean process was already running when this check began; it was not
killed, and the timing above is therefore explicitly NOT an exclusive serial
performance measurement. The source/axiom outcome remains a successful audit
against the checked imported oleans, not a claim of serial isolation.

No g_S<=13, no OMA.solution, and no rank upper bound is claimed here.
