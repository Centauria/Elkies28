# Coordinator verification: K28PrincipalRelations

Origin: accepted `smxb9nm13/m6`, direction d4. Original `SOURCE.sha256`,
all 80 `DEPENDENCIES.sha256` entries and `Receipt.sha256` passed. Independently
copied sources in `.scratch/elkies28-smxb9nm13-m6-review/` matched the member
bytes and compiled with two raw exit codes 0 and all 16 principal axiom reports
standard-only.

The semantic audit confirms the actual factorization direction, not an assumed
kernel relation: mapping the factorization of a principal ideal to actual
`ClassGroup` makes its class-product one, hence each `principalExponents` lies
in `ker universalPi`. `principalExponents_eq_of_factorization` recovers all
coordinates via count, and `finitePi_eq_proj` is the expected ordinary map.
`coe_scaledRaw` and `spanSingleton_scaledRawUnit` identify exactly the accepted
integral raw generator, with no use of the nonmaximal polynomial order.

Still missing: the full 92638-column actual family and individual proofs of
149155 numerical CSR/valuation (or full fractional-prime-power) equalities.
External GP/HNF exports remain supporting data only, not new Lean proofs.
There is no ordinary generation, integral surjectivity, lattice saturation,
class number or integral kernel equality here.

`bash replay.sh` revalidates the two sources and all dependency hashes, compiles
in dependency order with private outputs and regenerates a static Receipt only
after complete success. No global task closure is implied.
