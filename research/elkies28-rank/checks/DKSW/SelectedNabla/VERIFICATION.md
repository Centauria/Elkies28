# Coordinator verification: selected dyadic Nabla–Ribet Fitting assembly

## Accepted scope

`smx62h1pg/m3`, direction d6, is accepted as **Step 3's conditional same-module
assembly**. It is not an arithmetic production of the required families,
a general Theorem 1.2 proof, or a unit/ERH/rank theorem.

The frozen implementation and replay script were copied to
`.scratch/dk-sw-smx62h1pg-m3-review` and independently rebuilt with

```sh
bash .scratch/dk-sw-smx62h1pg-m3-review/replay.sh \
  > .scratch/dk-sw-smx62h1pg-m3-review/coordinator.stdout.log 2>&1
```

This exited **0 in 358,106 ms**. Four modules were freshly compiled,
including `InspectSelected`. All 12 axiom reports use only `propext`,
`Classical.choice`, and `Quot.sound`; no proof holes, custom axioms or
`native_decide` occur. Cached retained upstream objects are disclosed in
`RESULT.md`; this replay did not recursively rebuild the source library.
The retained `logs/compile-times.log` is the independent rebuild's timing
receipt. Adopted primary sources were byte-compared with this frozen review.

## Mathematical review

The module is literally `A ⊗[Z[G]] Nabla(markedFiniteSquare ...)`, on the
all-archimedean, empty finite marked-set dyadic square with the real
layer-smoothing set. `A` is the full dyadic minus ring. It is not an arbitrary
matrix cokernel or another Selmer module.

The principal ordinary-congruence theorem does not take the Fitting inclusion
as an input. It uses the retained `fitt_nabla_le_of_ordinary_congruence`,
whose `ribet_nabla_baseChange` uses the supplied quotient, cocycle, local-line,
place terms, Artin reciprocity and snake identities to produce the genuine
surjection and hence Fitting inclusion by `fitt_le_of_surjective`. Its
ordinary-reading hypotheses are the substantive precision, congruence,
annihilator-test and generating-column data. The target is exactly the span
of the inverse Stickelberger representative used by the analytic comparison.

The second call applies `dyadic_fitt_markedEmpty_eq_span_of_le` on the same
prime, representative, analytic evaluation and square presentation to obtain
the equality. There is no determinant division, inference from character
nonvanishing, or replacement of `inverseClassTheta` by R49's other word.

## Remaining inputs and downstream boundary

N, κ, their quotient/local Artin and snake data, the ordinary-reading system,
the analytic evaluation, and the finite generators/relation matrix remain
explicit hypotheses. The full-ring comparison avoids a claim to produce the
separate general component-to-full-ring passage. No auxiliary Hida/cusp data,
component decomposition, fully marked deletion, one-real normalization,
R49/R55 bridge, `hfit`, `haw`, or unit is manufactured.
