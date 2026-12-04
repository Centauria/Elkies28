# Two actual localized class characters; the three big classes have dimension two

## Result and scope

Let `K` be the K28 cubic field and let `S0` be the 20 primes above
`2,3,5,7,11,13,17,19,48463`.  This directory gives two explicit nonzero
quadratic characters of the **true** quotient `Cl(O_K,S0)/2`, not merely of the
old incomplete presentation.  In the order

```
(p1,p3,p2) =
(20650099,
 376018840263193489397987439236873583997122096511452343225772113000611087671413,
 315574902691581877528345013999136728634663121)
```

their Frobenius parities on the three big ramified primes are `(1,1,0)` and
`(1,0,1)`.  Together with the independently checked derivative relation
`r1+r2+r3=0`, this proves that the actual span `W` has dimension **two**.
No GRH or small-prime generation is used for `dim W=2`.

Consequently, under only the previously separated ordinary-transport and GRH
small-ideal-generation input `dim Cl(O_K,S0)/2 <= 15`, the full 26-place
localized class rank is at most **13**.  This is still a conditional corollary,
not an unconditional `g_S` bound and not a completed rank-28 theorem.  The Lean
file here only kernel-checks the abstract linear algebra; the number-field
certificates are external exact arithmetic, as explained below.

## The global elements

The public `FullMatrix/RelationInput.txt` (also
`.scratch/coordinator-full-relations/full_rels.txt`, SHA-256
`a7b522a226bfed89bc7838319e67659ed98627b79948dae868b5e5c432072145`)
has rows `[a,b,n,d]`.  Each represents `a+b*alpha` in the original KSW cubic
model and its norm `n/d`.  For each witness below, form the product of
`a+b*alpha` over the zero-based row indices in its support file.  The products
are nonzero.  Squared factors removed while compacting the discovery products
make no change to their quadratic extensions or local square classes.

| witness | support | factors after square removal | valuation columns checked | Frobenius parity `(p1,p3,p2)` |
|---|---|---:|---:|---|
| A | `chi110.support.txt` | 40,292 | 68,091 | `(1,1,0)` |
| B | `chi101.support.txt` | 40,202 | 68,135 | `(1,0,1)` |

`certify_two_witnesses.py` independently reconstructs these supports from the
kernel data and then ignores FEC-rank consequences.  It sums the **integer**
valuations from all 2,848,190 records (de-duplicating only the eight repeated
positive-control rows) and proves every sum even.  It also recomputes every
local bit below and the big-prime rows.  Its output is
`certify_two_witnesses.log` and `two_witness_summary.json`.  The per-support
SHA-256 hashes are `cf0e528e...d014` and `c8146815...ecf7`.

Because the accepted public HNF replay proves that every original principal
ideal is entirely supported on the retained degree-one factor base, the even
valuation sums prove that each witness product has an ideal square.  There is
no unexamined off-factor-base contribution and no nonzero residue-degree-two
valuation.  The M4RI rank is not needed for this statement.

## All 20 small finite places split

At an odd prime, even valuation and a square normalized unit residue imply
local square by Hensel's lemma.  `relation_odd_signs.tsv` records the 18 exact
square/nonsquare residue bits for every relation factor at all odd small
primes.  They were computed with `nfeltval(...,&z)` followed by `nfmodpr`;
multiplying square classes is XOR.  Both witness vectors are zero throughout.

At the two primes above 2, `relation_dyadic_logs.tsv` records the exact unit
logarithms modulo `q^(1+2e)`, at moduli `q^5` and `q^3` respectively.  The unit
cyclic structures are `[4,2,2]` and `[2,2]`, giving five even-component parity
bits.  Both witnesses have all five bits zero.  Together with even valuations,
this is the standard square criterion in the two dyadic completions: the unit
is a square modulo `q^(1+2e)`, and the higher kernel is 2-divisible.

These are local triviality statements, stronger than merely being unramified
outside `S0`.  That strength is necessary for descent to the localized class
quotient.  The make-safe example `K(sqrt(3))/K`, with big-prime parity
`(1,0,0)`, cannot descend since it contradicts the derivative relation.

## Real places are exact, not floating-point evidence

`relation_real_signs.tsv` has three negativity bits per factor.  The two
witnesses are totally positive.  `exact_real_intervals.py` replaces the numeric
root calculation used for discovery by a proof using three disjoint rational
brackets of width `10^(-100)`.  Exact integer evaluation of the cubic has
opposite signs at each bracket's endpoints, so the three brackets isolate all
three real roots.  Interval signs of every linear factor were checked for all
90,151 possible support rows, and the product of its three signs was checked
against the stored norm sign.  The exact result is
`EXACT_REAL_INTERVAL_AND_NORM_SIGN_CERTIFICATE_OK` in
`exact_real_intervals.log`; root brackets are in
`real_interval_certificate.json`.

## Frobenius at the big primes and descent

`relation_big_exact_signs.tsv` was computed by `nfeltval` and `nfmodpr` at the
ramified ideal in each big fibre, using the order `(p1,p3,p2)`.  Every factor
has valuation zero there.  A nonsquare residue gives parity 1.  XOR over each
support gives the displayed independent rows.

Every valuation of each global witness is even.  At all small primes, and at
the real places, it is locally a square.  Thus its quadratic extension is
everywhere unramified (including at 2), and every prime in `S0` and every real
place splits.  Artin reciprocity therefore gives a character of the true
`Cl(O_K,S0)/2`.  The big primes are odd and the witnesses are units there, so
the recorded residue symbols are exactly their Frobenius evaluations.  A
nontrivial evaluation also proves that the corresponding global quadratic
extension is nontrivial.

The columns of the two evaluation rows sum to zero: every fully split witness
found obeys the derivative parity relation.  More importantly, the two rows
have rank two.  Hence `dim W>=2`, while `(h'(theta))=J_small*r1*r2*r3` gives
`dim W<=2`.  The final step is compiled in `ClassCharacterDimTwo.lean`:

```
finrank_span_three_eq_two_of_character_evaluations
```

Both theorem axiom lists are exactly `[propext, Classical.choice, Quot.sound]`;
see `ClassCharacterDimTwo.log`.  No `sorry`, new axiom or `native_decide` is
used.

## Conditional `g_S<=13`

Let `u_i` be the unramified degree-one prime in `(p_i)=r_i^2*u_i`.  In the mod-2
class quotient, `u_i` is already trivial.  Adding the three big rational primes
to `S0` therefore quotients exactly by `W=span{r1,r2,r3}`.  Since
`dim W=2`, the existing conditional bound `g_{S0}<=15` yields `g_S<=13`.
The characters themselves and the statement `dim W=2` do not need this GRH
hypothesis.

## Discovery and replay data

`LeftKummer.c` was adapted from the public positive-controlled M4RI checker only
to discover left-kernel products.  `left_kummer.log` records 64 vectors, each
verified against all 92,638 original transpose rows, in 248.950 seconds with
1,708,260 KiB maximum RSS.  The subsequent direct checks, not this rank/nullity
computation, certify the two witnesses.  No `bnfinit`, class-number evaluation,
unbounded search, or new Lean import of the full relation matrix was used.

* `certify_two_witnesses.py`: direct selected-witness integer/local replay;
* `exact_real_intervals.py`: exact real-place certificate;
* `OddSmallSigns.gp`, `OddSmallSignsResume.gp`: odd local tables;
* `DyadicLogs.gp`: exact dyadic unit logs;
* `BigSignsExact.gp`: exact big Frobenius parities;
* `analyze_all_places.py`: the complete 64-vector comparison (restricted split
  kernel has big-evaluation rank 2 and every nonzero row satisfies the sum
  relation);
* `certificate_sha256.txt`: hashes of the principal data and receipts;
* `public_payload_check.log`: all seven public FullMatrix payload hashes pass.

## What remains unproved

1. The external principal-ideal/Kummer/Artin calculations are not yet imported
   as K28 theorems in Lean.  The Lean proof here covers only their linear-
   algebra consequence.
2. The numerical bound `g_S<=13` still needs the separately stated ordinary
   transport/exactness and GRH small-generation premise.  It is not promoted
   to an unconditional result.
3. This report does not prove `dim NormSel<=28`, construct the companion
   Kummer-killing functional, or prove the target Mordell--Weil finrank.  Those
   require the genuine factor transport and the separate point functional.
