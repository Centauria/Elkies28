# Unconditional ordinary generation at the Minkowski cutoff

This is a scoped ordinary-generation component, not the complete retained
factor-base presentation. For every number field, the source uses the actual
integral Minkowski representatives to show that prime ideals below the strict
`floor(Minkowski bound)+1` generate the ordinary ideal class group.

For genuine K28, it proves that all-prime and degree-one/prime-norm classes have
equal integral closures and equal genuine `F2Duality.twoSpan` at every cutoff.
Hence degree-one/prime-norm primes at the enormous Minkowski cutoff generate
the whole ordinary class group and its mod-square quotient. There is no GRH,
`hgen`, `hBDF`, `hH` or zero-free-region premise in these theorems.

This does **not** shrink the cutoff to 200440, construct the literal retained
`Fin 92638` family, prove that the retained columns generate, produce all
149155 raw rows, or establish integral kernel exactness. Those inputs remain
unproved. The remote `dim W=2` direction is untouched.

Fresh replay uses Lean 4.36.0 and the pinned 14-entry path, private output,
`-j1` and external fd-9 `flock`. The independently copied replay compiled the
one new module with exit 0 and all six standard-only axiom reports.
`MEMBER_SCOPE.md` gives the member's original scope and the BDF obstruction.
Only accepted BDF/core caches are adopted, not freshly rebuilt as new work.
Use a fresh `REPLAY_OUT` with `bash replay.sh`.
