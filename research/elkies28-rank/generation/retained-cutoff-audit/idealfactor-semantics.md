# `idealfactor` limit: documentation and local controls

These are external PARI observations, not Lean verification.

## Documentation and help availability

The official PARI documentation for [`idealfactor(nf,x,{lim})`](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#idealfactor), lines 724–751 of the local fetched rendering, states a *partial* factorization including prime ideals above rational primes **strictly below** `lim`. Its example uses `idealfactor(nf,A,3)` and shows primes above 2 but not 3.

The local `??idealfactor` attempt exited 0 through WSL but did **not** obtain help. The literal error, preserved in [idealfactor-help.stderr.txt](idealfactor-help.stderr.txt), was:

```text
sh: 1: /usr/bin/gphelp: not found
```

All numerical controls below used local GP 2.17.3, one process at a time, `prlimit --as=2147483648`, and `/usr/bin/timeout` with a 30-second limit. They used only `nfinit` on tiny polynomials, no BNF, class group, regulator, or ideal reduction search.

## Important input-form qualification

The first two controls used `A=idealhnf(nf,...)`, as does the pair replay. Both literals below **include 3 despite `lim=3`**, contrary to the unqualified strict-only reading of the documentation. Their guards correctly exited 1.

1. [idealfactor-control.gp](idealfactor-control.gp), `nfinit(x-2)`, `A=idealhnf(nf,12)`:

   ```text
   LIM_3_FACTORS=[[2, [2]~, 1, 1, 1], 2; [3, [3]~, 1, 1, 1], 1]
   ```

   Actual result: exit 1, 3411 ms, [command record](idealfactor-control.result.json).

2. [idealfactor-unramified-control.gp](idealfactor-unramified-control.gp), `nfinit(x^3-x-1)`, discriminant −23 (so neither 2 nor 3 ramifies), `A=idealhnf(nf,6)`:

   ```text
   LIM_3_FACTORS=[[2, [2, 0, 0]~, 1, 3, 1], 1; [3, [3, 0, 0]~, 1, 3, 1], 1]
   ```

   Actual result: exit 1, 3681 ms, [command record](idealfactor-unramified-control.result.json).

Thus neither control establishes a strict-filter contract for HNF input. These controls are retained as negative semantic observations; they are not described as passing documentation examples.

The companion [idealfactor-scalar-control.gp](idealfactor-scalar-control.gp) used the same discriminant −23 field but supplied `6` directly, rather than `idealhnf(nf,6)`. It **passed** (exit 0, 1985 ms), exactly reproducing the strict-limit example:

```text
SCALAR_INPUT_LIM_3_FACTORS=Mat([[2, [2, 0, 0]~, 1, 3, 1], 1])
SCALAR_STRICT_LIMIT_CONTROL_PASS p2_included p3_excluded factorback_ideal2
```

See [stdout](idealfactor-scalar-control.stdout.txt), [stderr](idealfactor-scalar-control.stderr.txt), and [command record](idealfactor-scalar-control.result.json). The controls therefore identify an input-form discrepancy, not a universal proof that the limit is ignored for all HNF inputs.

## Consequence for the 231-pair replay

The generated replay passes `1202630` as `idealfactor`'s `lim`, but gives it `J=idealhnf(nf,red[1])`. Therefore **do not call the run an independently verified strict-HNF-cutoff factorization**. Instead, its sound guards are exact:

- `idealred` satisfies `J*alpha = leftIdeal*rightIdeal` by an exact ideal product check;
- `idealfactorback(nf,F)==J` is required for completeness of the returned factorization;
- each returned prime must have `p<1202630`, inertia degree 1, `idealnorm==p`, and primality checked by `isprime`;
- every retained candidate factor must equal exact `idealhnf(nf,p,x-translatedRoot)` for a separately audited `(p,t,raw,retained)` Datum row, and the integer ideal exponent is retained.

Every one of the 231 executed pairs had `factorback=0`, so none reached candidate lookup. Hence the zero-candidate outcome is a negative result for these bounded exact reductions, not a theorem of nonmembership. In particular, no positive certificate is being inferred from an incorrect limit, and no second full replay was run after discovering the HNF semantic discrepancy.
