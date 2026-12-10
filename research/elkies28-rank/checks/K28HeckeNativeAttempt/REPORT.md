# Bounded native Hecke class/unit attempt

## Result

**No actual ordinary class number, no full BNF, and no complete unit system was
obtained.** This is a bounded computation failure report, not a mathematical
disproof and not a group candidate. The latest corrected unconditional attempt
ran for 1200.204 seconds before its watchdog returned 124, with no group or
unit output.

Do not take a reported external class-number candidate from this report: it
comes with neither a BNF artifact nor unit-saturation certificate.

## Object and important order-index convention

The defining field was read from `proof/K28Cubic.lean`, not assumed a formula.
The source uses the monic KSW model `h = X^3 + A X + C` with
`A = -35676022072134269484503481261046298223875964999429256003` and
`C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498`.
The explicit maximal order was read from `proof/K28MaximalBasis.lean` and
`proof/K28MaximalClosure.lean`.

Hecke's `index(O)` is `[O : Z[alpha]]`. For this construction it must remain
`64023127168000`. The saturation `[O_K : O]` is 1 because `O` already is the
source-certified maximal order. These indices are NOT interchangeable.
An earlier local setup overwrote `O.index = 1`; all attempts made with that
setup are retracted as unreliable attempts, not counterexamples. No numerical
result was salvaged from them.

The corrected construction keeps the absolute equation index intact and uses
the source maximality certificate rather than forcing a different discriminant.
`ClassCountIndexReduction.lean:64-73` says explicitly that its class bound is
an unproved analytic hypothesis; it must not be used as the exact class number.

## Corrected bounded attempt

Native Julia 1.13.4 with Hecke 0.41.4 and Nemo 0.58.0 was actually invoked.
The corrected call was `Hecke.class_group(O; GRH=false, redo=true)`. It printed
the correct retained index, source order discriminant, maximality registration,
and native GRH factor-base bound 200282 before timing out. No class structure,
BNF, regulator or fundamental units were printed.

A diagnostic corrected `_class_unit_group` run with both GRH flags disabled
showed that the largest factor base contained 18092 ideals. Only rank 3071 of
18092 had been obtained, with current internal `h = 0`; hundreds of thousands
of random ideal tests did not raise that rank. These are intermediate search
statements only, not an upper bound, lower bound, or inability theorem. This
run hit its hard 1200-second watchdog with return code 124, elapsed
1200.437000 seconds, again no exact numeric result. No further search or enumeration is
authorized by this record.

## Smaller verified diagnostics

The corrected native construction retained `index(O)=64023127168000` and
checked representative complete decompositions at the small primes 2, 3, 5,
7, 59 and 139 using their actual norms and ramification indices. Examples:
`prod N(P)^e(P) = 2^3`, `3^3`, `5^3`, `7^3`, `59^3`, `139^3`. This includes
ramification where present; cubic is not always unramified.

A factor-base degree-limit diagnostic found that `complete=true` overrides
`degree_limit` in Hecke `NumFieldOrd/NfOrd/Ideal/Prime.jl:530-537`. With bound
1000, `complete=false, degree_limit=1` returned 188 degree-one ideals;
`complete=true` returned 319 ideals, including degrees 2 and 3. This is not a
class-group computation.

## Bounds and units

Unchanged source box and residue replay scripts returned exit 0. They establish
their own checked statements; they are not an exact-h calculation. In
particular, the supplied approximately `8.70455e64` value is an ordinary `h`
upper after division by the regulator lower bound, NOT an `hR` upper. The
actual residue `hR` upper is approximately `1.64995e71`. An earlier message
mislabelling that interval was explicitly retracted.

The unit box replay yields its exact source regulator lower bound, not an exact
regulator. No independent full-rank unit lattice and saturation proof emerged
from the bounded Hecke attempt. A candidate approximate regulator, a random
small-prime relation, or a numerical rounded class number must not be promoted
to a proof.

`Class_count` and `class_group` in any report mean the ordinary ideal-class
number of the certified maximal order, not a conditional or partial relation
quotient. No BNF is claimed, no ordinary h is claimed, and no complete units
are claimed.

## Reproduction location (non-log deliverables only)

Actual `.jl` scripts, native timing logs, `common.jl`, local replay runners and
the detailed private result record remain in the private directory
`%TEMP%\k28-class-candidates-83fa6e0c4e2245bb`. In particular,
`corrected_class_try.jl` has its native terminal record in
`corrected_class_try.log`; `identities.log` contains the factor-base filter
comparison. Logs and generated binaries are not committed here. The detailed
record also lists the early invalidated API/debug attempts so that they cannot
be mistaken for independent numerical results.
