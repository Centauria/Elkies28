# GRH-conditional unit discovery probe (no certificate)

This was a bounded attempt to find explicit unit candidates for a possible
future global ray-character construction. It is not a class-group or Selmer
computation, and no numerical result from default `bnfinit` would establish the
unconditional target. Official GP documentation describes those results as
GRH-conditional.

The first script form passed `[h,P]` to `bnfinit`; GP required an `nfinit`
structure. This is retained in `probe.type-error.log`. The corrected probe
called `nfinit([h,P])`, followed by `bnfinit(nf,1)`, with a 1 GiB maximum
stack and a 90-second process limit. It reported `PARI stack overflows` at
1,000,001,536 bytes while executing `bnfinit`, returned no BNF and no unit
candidate. Later unmatched-brace diagnostics resulted from skipped parser
code after that initialization failure and were not treated as output.

The project log `probe.log` is the receipt. No exact unit, norm assertion,
class bound, ray character, Kummer functional, or rank upper bound was
obtained. The search was not enlarged and no GRH assumption was promoted.
The swarm ended separately, with two accepted scoped results; its label does
not settle the original Elkies rank target.
