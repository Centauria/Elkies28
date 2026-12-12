# Non-scalar outside-prime certificate

Lean source: `proof/K28NonScalarOutsideCertificate.lean`.

## Interfaces

- `scaledRawExponents_eq_zero_of_not_dvd_absNorm`: zero scaled valuation from the exact absolute norm of the integral scaled principal ideal and an actual under-ideal equality.
- `count_c1Unit_zero_of_not_dvd`: the independent leading-coefficient correction.
- `primeCharacter_eq_zero_of_smallRationalPrime` / `primeCharacter_eq_zero_of_c1_dvd`: genuine nine-bad-rational-prime transport, specialized to the seven factors of `c1`.
- `eq_datum_of_scaledRaw_mem`: actual height-one prime uniqueness from a datum, its exponent arithmetic, and membership of the same scaled integral element.
- `scaledRaw_mem_datum_of_norm_dvd`: selected-datum membership from root congruence, coefficient arithmetic, and algebraic norm divisibility.
- `outside_cancellation_of_prime_cover`: usable `houtside` component for `row_relation_of_principal_modTwo`; it requires selected primes to equal actual datum primes.
- `outside_cancellation_of_norm_dvd`: variant deriving all selected memberships from per-datum arithmetic facts.

The absolute ideal norm `N` and algebraic norm factorization are intentionally distinct inputs. No global raw/ordinary injectivity, integer-kernel exactness, complete class-group presentation, GRH, ordinary mod-two generation, extra axiom, `sorry`, or `native_decide` is used.

## Small audits in the same Lean build

- The actual first-row coefficients are instantiated at `K28R000.datum106` (rational prime 619), proving scaled membership and uniqueness of any over-619 prime containing that same scaled element.
- At an arbitrary prime with `below v = 23`, the exact first-row scaled absolute ideal norm and the separate `c1` count prove the raw character component zero.

## Inputs still required for another full row

For its selected datum family, supply the exact scaled absolute ideal norm equality, actual selected/datum ideal equalities, per-datum coefficient non-divisibility, and a rational-prime cover `p | N => p | c1.natAbs ∨ ∃ i, p = datum[i].rationalPrime`. The convenience theorem additionally needs raw-column bounds, coefficient/root congruences, and divisibility of the algebraic norm by every selected rational prime; these yield the required memberships. Selected-family parity/injectivity and raw row lookup are separate inputs to the final row-relation assembly, not hidden in this certificate.

## Build status and exact failed source

**The current source has been independently replayed by the lead agent, with actual result `OUTSIDE_LEAD_RC=0`.** The lead's whole-file invocation is `lake env lean -j1 proof/K28NonScalarOutsideCertificate.lean`. Its short receipt, including the source hash comparison and all 17 standard-three-axiom assertions, is `lead-replay.stdout.log`. The successful command was `lake env lean -j1 proof/K28NonScalarOutsideCertificate.lean`.

The earlier source and failed log are retained as diagnostic history, not as the state of the current proof. They are in `build-command.txt`, `build.log`, `build.rc`, and `K28NonScalarOutsideCertificate.failed-build.lean`; `assert_axioms_only` validly rejected declarations containing errors in that file. No `sorry` or new axiom was introduced by the repairs.

The successful source uses the fully qualified `Elkies28.K28RawKummer.scaledRaw_ne_zero`. The 23-adic audit now transports its integer ideal expression with an explicit `calc`; the last cast step is `by norm_num [hv]`. This last step was corrected during lead replay beside the otherwise equal agent post-build source, and is reflected in the hash recorded by the replay. The resulting main theorems and both audit statements genuinely passed with exactly `propext`, `Classical.choice`, and `Quot.sound`.

This module is an arithmetic component, not an unconditional full matrix-row family and not a proof of ordinary modulo-square generation.
