# Actual p=3 prime-fibre certificate and uniform literal transport

## Proved result

`PrimeThreeLiteral.card_underFiber_v3bad` proves, with no numerical premise,
that the literal normalized-factor `under`-fibre over `v3bad : e28Normal.badPrimes (𝓞 ℚ)`
has exactly three elements.  Thus one actual summand in the remaining 26-place
calculation is discharged, not merely counted in a different model.

`PrimeThreeLiteral.card_underFiber_eq_K28_span_natGenerator` is the uniform
naturality theorem needed for all other summands.  For every rational height-one
place `v`, it identifies the actual normalized-factor under-fibre with
`primesOver (span {(natGenerator v : ℤ)}) (𝓞 K28Cubic.K)`.  The proof transports
prime ideals (`primesOverRingEquiv`, `factorPrimesOverEquiv_K28`) and proves the
`under`/`LiesOver` compatibility with `Rat.IsIntegralClosure.intEquiv`; a bare
height-one-spectrum equivalence is not used as a substitute for this step.

## K28 arithmetic used

`K28PrimeThree.card_primesOver_three` proves that exactly three primes of the
actual maximal order lie over `(3)`.  No maximal-order presentation, PARI
factorization, field-discriminant assertion, GRH, or external axiom is assumed.

* `exponent_dvd_norm_derivative`: if theta generates a number field, its
  Kummer--Dedekind exponent divides the integer norm of `minpoly'(theta)`.
  This follows from `conductor * different = (minpoly'(theta))`; no maximality
  of the polynomial order is needed.
* For the K28 root, the multiplication matrix in `(1,theta,theta^2)` gives
  `Norm(h'(theta)) = 4*A^3 + 27*C^2`.  Exact `norm_num` arithmetic proves this
  is not divisible by 3, hence 3 does not divide the exponent.
* Kummer--Dedekind and the kernel-checked normalized-factor identity for
  `h mod 3 = X(X+1)(X+2)` prove distinctness and exhaustion, giving cardinal 3.

## Exact remaining scope

This is **not** a proof of `T.ncard = 26`, `dimE28UnitSquare = 29`,
`Module.finrank ℤ elkies28.Point = 28`, or `OMA.solution`.  Eleven bad-prime
fibres have not been numerically certified, and the separate localized class
2-rank bound `≤ 12` is untouched.  The first outstanding finite certificate is
the actual `p = 2` fibre (GP suggests two primes, `e = 2,1`), and the last is
the actual `P2` fibre (GP suggests two primes, also `e = 2,1`).  These GP values
are targets only, not premises used in this component.  Likewise 7/11/13's
non-monic-order residue behaviour is not inferred from the p=3 calculation.

## Reproduction and audit

From `.ultramath/smx45zphn/m1`, run `./build.sh`.  It serially runs:

```bash
export LEAN_PATH=".:../../../.scratch/descent-export:${LEAN_PATH}"
lean -j 1 -o K28PrimeThree.olean K28PrimeThree.lean > checks/K28PrimeThree.log 2>&1
lean -j 1 -o PrimeThreeLiteral.olean PrimeThreeLiteral.lean > checks/PrimeThreeLiteral.log 2>&1
sha256sum K28PrimeThree.lean PrimeThreeLiteral.lean \
  K28PrimeThree.olean PrimeThreeLiteral.olean \
  checks/K28PrimeThree.log checks/PrimeThreeLiteral.log > checks/SHA256SUMS
```

The final run exited 0 for both modules; see `checks/exit-status.tsv`.
Source/olean/log hashes are in `checks/SHA256SUMS`.  The K28 log has no
warnings; the literal log has four style-only `letI` warnings and no errors.
Every audited `#print axioms` output is exactly contained in
`{propext, Classical.choice, Quot.sound}`.  Deliverable source scans found no
`sorry`, `admit`, `native_decide`, `opaque`, added `axiom`, or error-recovery
`sorryAx` in the final axiom reports.  No GP computation was used.
