# Coordinator verification record

`smx5q390f/m4`, direction d6, was accepted after a direct statement and proof
review and a frozen replay. This is a **conditional** full-dual Fitting producer:
it does not manufacture the covariant Fitting member or the presentation.

## Independent replay

The coordinator checked all submitted and R23 dependency hashes, copied the
three new modules and the inspector to a separate directory, and ran

```sh
bash .scratch/dk-sw-smx5q390f-m4-review/replay.sh
```

The replay exited **0 in 35 seconds**. Lean 4.36.0, Mathlib `fc4f59e5` and
DedekindZeta `15f9d0d3` were checked. All six retained R23 AwayTwo modules,
the three new modules and `Inspect.lean` were rebuilt in independent output
locations, under the shared lock and with `-R` for all source roots.

There are 26 reports from the retained sources and 19 from `Inspect`; every
list contains only `propext`, `Classical.choice` and `Quot.sound`. The member's
new three implementation modules intentionally rely on `Inspect` for their
principal reports. Source scanning rejects `sorry`, `admit`, custom `axiom`,
`opaque`, `unsafe` and `native_decide`. The expanded main signatures contain no
placeholders and no `sorryAx`. The replay terminal receipt is

```text
M4_FULL_DUAL_FITTING_REPLAY_OK: 26 retained + 19 inspected reports; standard axioms only.
```

Logs, compile times and expanded lifecycle statements are in
`replay-build/logs/`; `sources.sha256` covers all six retained and four source/
inspection root files, with both source revisions. `Independent.audit.log`
additionally records the coordinator's independent axiom count and frozen
rebuild result.

## Mathematical checks

`linearDualQZEquiv` is a legitimate equivalence from Z/d-valued functionals
to all Q/Z-valued characters when the module is d-torsion, not merely an
inclusion. Its exponent d is the actual exponent of the finite ray-class
module. Then `pontryaginDualEquivQZ` is proved group-ring linear, with
basis-g action mapping a functional to inverse precomposition.

The library `New.Selmer.fitt_pontryaginDual_eq` computes the whole transpose
Fitting ideal over a square-presented group ring representation. Consequently
this is a theorem about membership in the full-dual ideal, not about individual
annihilated characters. The minus-ring involution fixes the `(1+c)` relation
under c²=1 and agrees with integral scalar inversion. Base change then gives
exactly θ# in the Away2 minus ring's Fitting ideal, and the original R23
consumer is applied without weakening its module or quotient.

The remaining inputs are entirely explicit: the full-ray module's square
presentation, tensor finiteness instances, and an actual full-ring covariant
Fitting member. The theorem neither constructs these nor identifies them with
R32's one-real AssembledModule or normalized dyadic representative. It does
not assert `aw` directly, a global DK13 statement, a completed unit, DKSW,
classical Brumer–Stark, or the original ERH/rank goal.
