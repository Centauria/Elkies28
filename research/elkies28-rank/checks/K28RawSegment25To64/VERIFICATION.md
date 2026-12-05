# Coordinator acceptance record: K28RawSegment25To64

## Acceptance, not an Ultramath verdict

There is no report waiting to judge and no `ultramath_verdict` was issued
for `m3`; its run ended without a solution. The coordinator reviewed the
actual left-behind source and independently established this bounded segment.
The 13-column predecessor `K28RawSegment25To37.lean` is not included: the
larger unified segment imports only the 28 modules listed in `modules.txt`.

Checks performed:

- `rawSegment` is an actual `Fin 40` family of height-one primes in `𝓞 K28Cubic.K`.
- Every raw column and root assignment is checked against the raw data; the
  coefficient/root substitution is not obtained from GP print order.
- Each per-prime Kummer–Dedekind construction uses a proved numerator-discriminant
  coprimality certificate, genuine monic factors, complete residuals, and the
  actual ideal-class map. It is not decomposition in the nonmaximal polynomial order.
- The seven full-split scalar rows match zero-based CSR columns exactly.
- Fresh independently copied compilation has 28 successes and 229 standard-only
  axiom reports; no `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`,
  `External.*`, custom axiom or `implemented_by` was accepted.
- Compiler-linter messages such as `letI` or unused simplifier arguments are
  retained but do not mark a source error or imply a proof hole.

## Reproduction

`bash replay.sh` repeats the full new-source reconstruction, does not rely on
the member `out/` cache and writes fresh `verification/` receipts only after
success. `SOURCE.sha256` is the guarded input manifest. `artifacts.sha256`
contains private olean hashes. `Receipt.sha256` covers completed sources,
reports, environment, status and logs. Log-only trailing whitespace is
normalized; mathematical source bytes are unchanged.

Fresh here applies to the 28 listed modules; the accepted fixed-67
`K28PrimeThree` cache remains an adopted dependency. The original goal remains
**NOT YET**, because global class generation/exactness, small-local rank,
BDF obstruction elimination and the separate `dim W=2` input are not supplied.
