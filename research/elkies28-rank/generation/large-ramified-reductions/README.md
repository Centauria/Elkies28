# Large ramified-ideal reduction: bounded discovery

This experiment concerns ordinary K28 arithmetic, not the normalized-factor
field. The three literal `(p,r)` pairs are read from the proved maximal-order
expressions `(p, θ-r)` in `proof/BigPrimeKummer.lean` and
`proof/K28LargeRamifiedDecompositions.lean`. The GP source and output do not
assert the normalized small-to-full map, vanishing of an arbitrary character on
`largeRamifiedW`, or ordinary generation.

## Accepted run

`attempt.gp` uses the genuine maximal-order field prefix and integral-basis
control copied from the already accessed first-residual experiment. For each
literal ideal `W=(p,θ-r)` it verifies primality, the modular root and
`N(W)=p`. It then uses exactly one extended reduction
`idealred(nf,[W,1])` and verifies `J·α=W` before factoring the reduced ideal.
The bound requested from `idealfactor` is 1202630, just above the independently
replayed rational-prime cutoff 1202629. It is not the obsolete BDF parameter.
The actual process was one `gp` process with a 2-GiB address-space limit and a
240-second wall-clock timeout, with no `bnfinit`, GRH input, or full class/unit
computation. The recorded process exit is 23, the explicit completion marker.

The independent `verify_result.py` checks the literal rows, guards, absence of
GP errors, three factorback comparisons, and saves `lead-verification.json`.
The actual results are:

- index 0: `p=20650099`, `r=3215712`; `J=W`, `α=1`, factorback incomplete;
- index 1: the P1 pair; `J=W`, `α=1`, factorback incomplete;
- index 2: the P2 pair; a genuinely different reduced `J` and fractional `α`,
  with only the partial factors `2^1` and `3^2` listed, and factorback incomplete.

So all three exact factorback comparisons fail. No retained ordinary-class
representative was found here. The degree-one flags printed after an incomplete
factorization apply only to disclosed partial factors, never to the missing
complement. These checks do not prove nonmembership, nonprincipality,
`ker characterEvaluation ≠ ⊥`, or failure of ordinary modulo-square generation.

## Rejected drafts

Two early write/replay attempts suffered a nested-brace parser error and then
an incorrect non-extended `idealred(nf,W)` call plus a malformed output loop.
Those artifacts' error output is not accepted numerical data. The fixed run
uses the same extended-reduction form as the previously validated residual
experiment. `emit_flat.py` reproduces the accepted input; the old invalid
nested-loop source is retained only as a diagnostic, not as an arithmetic
component. Large dependency transcripts are intentionally not committed.
