# Localized class quotient interface

**Status: checked generic Lean interface. It gives conditional numerical shapes,
not an instantiated K28 class bound and not a Selmer or MW-rank proof.**

`formal/LocalizedClassInterface.lean` transports a full ordinary class-group
factor-base presentation through `ClassGroup.extendedHom`.  retained generators
need not generate the ordinary class group.  Instead:

* generation descends when omitted generators are killed by localization;
* integral row relations restrict to retained columns and descend through the
  extended homomorphism, without requiring relation completeness;
* `classTorsionRank2_integer_le_fifteen_of_restricted_payload` has the shape of
  the 149155 by 92621 matrix, under explicit `hgen/hkill/hempty/hA/hr`;
* `classTorsionRank2_integer_le_twelve_of_three_extra_relations` is an honest
  consumer for a hypothetical true localized matrix B with 149158 rows, hB
  and rank at least 92609.  It constructs none of those inputs.

The `twoSpan` character proof uses surjectivity of the extended homomorphism.
The separate finite-type interface passes through the existing
`ClassRankMatrix.twoRank_le_card_sub_of_le_rank` and takes its finite class-group
assumption explicitly.

The remaining lemmas formalize that `x+y=0` makes y redundant, while
`2*r+u=0` makes u zero modulo squares.  These express the f=2 and `(p)=r^2*u`
parity eliminations without asserting any large-prime class vectors.

Independent replay: Lean 2.77 s, all ten principal declarations and the two
consumer declarations have only `propext`, `Classical.choice`, `Quot.sound`.
Hashes and `REPORT.md`/`ConsumerCheck.lean` are kept in this directory.  See
`../LocalizedClassInterface.log/.time` for the persistent module receipt.

**Not discharged:** the concrete K28 ideals and keep labels, GRH/factor-base
hgen, hkill, HNF integer relations to hA/hempty, the full 92606 kernel
certificate, any new B/hB or its rank increase, the actual 16+g_S bridge, or
`rank_elkies28`.  The matrix row rank `hr` is not the actual independence of
three ramified classes, which is separately constrained by the derivative
no-go relation.
