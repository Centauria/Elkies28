# Residual-source identification probe

[Probe.lean](Probe.lean) evaluates actual `KrylovData.residualRow` labels.
[probe.stdout.log](probe.stdout.log) records the first 32 source rows and the
first four positions whose source row is strictly below 133640:
`0,1,3,4`.

The first two labels are **34672** and **31408**, so a relation at either is
not supplied by the previously proved scalar-tail cases. The third initial
label 139758 is already scalar. Positions 0 and 1 correspond to
`certifiedRow 83418` and `certifiedRow 83419` by the certified pivot/residual
partition, but these observations alone prove no character-evaluation row
relation.

Actual result: `RESIDUAL_PROBE_RC=0`, recorded in [probe-result.txt](probe-result.txt).
This is a lean-side **data probe**, not an arithmetic completion. A new
localized relation still requires the exact CSR, norm, selected maximal ideals,
valuations, coefficients, and finite bad-fibre certificates. No ordinary
modulo-square generation statement follows.

The restricted follow-up task for the first explicit residual-side non-scalar
row is in the separate `residual-row-zero/` directory. Its generated `.olean`
or `.ilean` artifacts, if any, are cache/scratch outputs, not committed proof
certificates.
