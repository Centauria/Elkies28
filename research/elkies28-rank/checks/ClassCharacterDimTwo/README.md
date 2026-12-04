# Two Kummer characters: checked scoped computation

## Claim and exact scope

The accepted `smx49f8oy/m1` report constructs two products of the actual
corrected KSW `iso` relation elements. They have even valuations at every
ideal in the checked principal-ideal factorization, are locally square at all
20 small finite places, are totally positive, and have big-ramified Frobenius
parities `110` and `101`. Local triviality at the small places allows descent
to characters of the genuine small-localized class quotient, not just its old
presentation.

Together with the exact derivative ideal relation `r1+r2+r3=0`, this gives
`dim W = 2` for the actual big classes. Only the final abstract linear algebra
is in Lean here. The class-field/Artin transport and the explicit number-field
arithmetic remain external exact computations, not imported Lean theorems.
The conditional upper bound `g_S <= 13` still uses ordinary transport plus
GRH small-ideal generation. The characters themselves do not discharge this
generation input and the report is not an unconditional rank proof.

## Replayed inputs

The coordinator read `Claim.md` (a copy of the submission), the GP producers
for odd, dyadic, real and big-prime data, the support reconstruction script and
the Lean module. Fresh runs of `certify_two_witnesses.py` and
`exact_real_intervals.py` in `.ultramath/smx49f8oy/m1/` exited 0. They confirmed:

- supports of sizes 40,292 and 40,202, with maximum row indices 90,093 and
  90,102 respectively, inside the 90,151-row local tables;
- 68,091 and 68,135 valuation columns, all even;
- all 18 odd-local and 5 dyadic-local bits zero;
- exact real-sign bits zero and big evaluations `110`, respectively `101`;
- the stated support and relation-input hashes.

The exact real certificate checks integer polynomial signs at disjoint rational
root brackets and integer endpoint signs of every used linear factor. The
initial numerical root search only proposes brackets; the subsequent integer
sign and disjointness checks certify them. The dyadic logs use the displayed
unit cyclic structures `[4,2,2]` and `[2,2]`, modulo `q^(1+2e)`, and check the
even-coordinate components. The big evaluations use the corrected `iso`, not
the rejected old `a+b*theta` substitution.

All existing table/support hashes in `certificate_sha256.txt` passed. The two
fresh replay outputs are `certify_two_witnesses.handover.log` and
`exact_real_intervals.handover.log` in the member directory. The coordinator
did **not** regenerate all 90,151 GP rows independently; it inspected the GP
programs and complete-production logs, then recomputed the selected witnesses
from those tables. This limitation is explicit. The external HNF completeness
of the principal-ideal factorization uses the previously checked public replay.

`ClassCharacterDimTwo.lean` proves that evaluation rows `(1,1,0)` and
`(1,0,1)`, together with `r1+r2+r3=0`, force the three-vector span to have
dimension two. Its replay reports only `propext`, `Classical.choice`, and
`Quot.sound`.

## Remaining gap

No unconditional `g_S <= 13`, genuine `T.integer` transport of the external
certificates, or final Mordell--Weil equality was established. Now that the
independent real-sign theorem proves `g_S >= 13`, the class objective is sharp:
prove `g_S <= 13` without a hidden GRH hypothesis, equivalently establish
`g_S = 13`.

## Independent m3 replay

A second member independently recomputed the three big residue rows through the
literal `alpha=-(beta+k)/c1` model transport. Its verifier does not just read the
old big-evaluation table. The coordinator reran it successfully (3.80 seconds,
666,500 KiB RSS) and obtained the same two support hashes and rows `110`,`101`.
The supplied root script did not itself assert repeatedness, so the coordinator
also checked `3*r^2+A=0 mod p` at all three big primes. All three derivative
checks passed, excluding substitution of the simple fibre root. The copied Lean
helper rebuilt again in 2.26 seconds with exactly the three standard axioms.
See `M3Report.md`, `M3Replay.log`, and `M3Lean.log`.

This is an independent finite/model review of the same conditional class
certificate. Neither replay regenerated the odd/dyadic primitive tables. The
swarm has now finished with four scoped accepted results; its `solved` label
means those bounded directions finished, not that the original elkies28 rank
equality has a proof. In particular, m3's separate-functional gap was already
filled by `RealSignClosure`, but GRH-free `g_S<=13` remains open.
