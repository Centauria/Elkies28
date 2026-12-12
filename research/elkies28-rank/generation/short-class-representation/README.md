# Bounded B5 row-0 representation attempt

## Actual status

**No complete retained-prime representative was found. No nonmembership,
nonprincipality, surjectivity, ordinary-generation, or `delta = 0` conclusion is
claimed.** The positive result below is exact external arithmetic; it is not new
Lean/kernel verification. The only row considered is zero-based `shortIdeal 0`,
the first row in the prior `all22.json`; the calculation was not widened to all
22 rows.

## Exact result: strip four fully labelled retained prime factors

`exact_residual.py` uses the existing rational-linear multiplication tensor and
works throughout in the ordinary K28 maximal-order basis `(1, theta, eta)`.
For `I = shortIdeal 0 = z O + u O` it writes

```text
I = R * P(137,130) * P(263,37) * P(643,274) * P(33647,10680).
```

Here `P(p,t) = (p, theta-t)`. These are translated-root labels, **not raw roots**.
The retained ordinary indices and the independently decoded raw `keepCode`
coordinates are:

| p | translated t | retained index | raw column | raw root |
|---:|---:|---:|---:|---:|
| 137 | 130 | 38 | 38 | 49 |
| 263 | 37 | 58 | 58 | 23 |
| 643 | 274 | 127 | 127 | 276 |
| 33647 | 10680 | 3550 | 3550 | 16455 |

For every factor, both `z` and `u` vanish in the checked residue map,
I=P·(I:P) once the exact ideal colon is constructed, `absNorm(P)=p` is used
for the norm comparison, and `v_p(N(I))=1` together with generator membership
forces `v_P(I)=1` and zero valuation at every other prime above `p`. This is an
ideal-factorization argument. Residue tests alone cannot factor all primes of
the field, and cannot identify non-split primes from their small degree-one
residue test; any short-ideal factorization is ordinary K28 arithmetic only,
not the `K28` versus `FactorField` transport used in descent.

The exact integral residual lattice has row-HNF basis (rows are triples in
`(1,theta,eta)`)

```text
R = [ 3, 34938066147,
        1302803287442024925923999736759627803522921731159162231728000 ]
    [ 0, 52766313600,
        3973862952347615671082552220425866241411472597823863165984000 ]
    [ 0, 0,
        4686920242779701363041725089831420340771824135571864536342400 ].
```

The script computes each colon `L:(p,theta-t)` by an exact modular kernel and
proves equality of the displayed product by checking both ideal inclusions:
`P*(L:P) subset L` generator by generator, the norm drop by exactly `p`, `L
subset L:P`, and hence `R_new*P = L`. Thus all four displayed product factors
are verified ideal factors, with no reliance on PARI. Each intermediate
fractional-ideal lattice is additionally checked to be closed under multiplication
by the full order generators 1, theta, and eta, so the equality is not merely a
comparison of additive lattices. The lead rerun returned `CLOSURE_RC=0`; the
same numerical identity and zero tiny-box candidates were obtained. The source
hash in residual.json changed because this closure check was added.

The lead independently replayed the exact-reduction script and
the job runner (exit 2, no PARI). Replay receipts are
`lead-replay.stdout.log`, `lead-replay-result.txt`,
`lead-closure.stdout.log`, `lead-closure-result.txt`, and
`lead-gp-replay.log`/`lead-gp-result.txt` (the preparer result code is 2, which
means zero PARI attempts; this is not an arithmetic failure). `lead-evidence-check.log`
also confirms zero PARI attempts from both JSON receipts and that all four colon steps
passed. `lead-replay-result.txt` recorded the old residual JSON hash before these closure assertions; the JSON now contains
the updated residual certificate. No PARI executable was found in that replay.

Exact cross-checks recorded in `residual.json` are:

* direct determinant of the nine-generator ideal lattice equals
  `N(I) = 578361278226869020196257191355508239774844254478538276175910676593618542825297920000`;
* the separately coded tensor norm and resultant norm of `z` agree, and
  `N(I)^2 = |N(z)|`;
* explicit ideal lattice equality `I^2 = (z)` is replayed;
* `N(R) = 741934510046105573509821347925098690503754815144901758384085026129920000`;
* the known factorization and the existing Miller--Rabin compositeness witness
  are replayed, without any new trial division or Pollard-rho search.

The `[-1,1]^3` box in the displayed row basis contains 26 nonzero vectors.
None has absolute norm `N(R)`, so none gives `(x)=R` and the requested complete
certificate. There are therefore **zero candidates from this deliberately tiny
box**, not a proof that no larger vector works.

## Precise remaining obstruction

The displayed identity is a reduction, not a solution. In `C/2C`,

```text
q([I]) = [R] + sum([P]) + 2C.
```

The sum is in `range(ordinaryPiModTwo)`, so `q([I])` is in that range exactly when
`[R]+2C` is. `R` is not asserted to be two-torsion, and `q([R])` is deliberately
not written.

A sufficient exact completion is an integral `x in R` whose valuations strictly
exceeding those of `R` occur only at retained ordinary primes. Then
`R*(x)^(-1)` has retained support, and the displayed identity supplies the
required complete ideal identity for `I`. Equivalently,

```text
|N(x)| = N(R) * S,
```

where `S` is a positive integer supported on rational primes at most 200440.
This condition must still be checked by exact ideal products/valuations and
prime labels, not merely by the norm equation.

After removing the four selected factors, the **existing incomplete** norm
factorization leaves unresolved composite

```text
9869344290604588730644084195564034881130895803551.
```

Thus even the ordinary scalar norm has not been completely factorized through
the retained factor base. This and the empty 26-vector search are bounded
negative evidence only; they establish no impossibility.

## Exact PARI transport prepared, but not executed

`attempt.gp` is generated by `make_gp.py`. It uses the real cubic model

```text
h(X) = X^3 + cubA X + cubC,
eta = (X^2-kX-2*xiD)/c1,   etaD = -2*xiD.
```

Elements `(a,b,e)` are encoded exactly as
`a+bX+(e/c1)(X^2-kX-2*xiD)`, including rational denominators and the sign
`etaD=-2*xiD`. A translated root `t` is encoded by `theta-t`, while raw-root
transport remains `t = -(c1*r+k) mod p`. This is ordinary K28 arithmetic, not a
normalized `FactorField` model.

The one prepared GP script would check `nf.disc`, the unimodular lattice
transport, exact ideal square, prime valuations, and residual product identity
before one `idealred(nf,[R,1])` and one partial `idealfactor(...,200441)`. It
calls neither `bnfinit`/`bnfisprincipal` nor a class-group/unit/regulator search.
`idealred` failure to trivialize would not be nonprincipality evidence, and a
candidate would still require independent exact verification.

### Why it was not run

The host's PowerShell `gp` resolves to an **Alias for `Get-ItemProperty`**, not
PARI. The literal discovery transcript is in `environment.txt`:

* `where.exe gp.exe gp pari-gp pari-gp.exe gp64 gp64.exe sage sage.exe`
  returned exit code 1 and `INFO: Could not find files for the given pattern(s).`
* `wsl.exe -- bash -lc 'command -v gp; command -v gp.exe; command -v sage'`
  returned exit code 1 and no path.

No executable or version was obtained. No alias was executed, no software was
installed, and **zero actual PARI arithmetic attempts and zero actual PARI CPU
seconds occurred**. This is an operational tool gap, not a reported failure of
`nfinit`, `idealred`, or arithmetic nonmembership.

`run_gp.py` accepts only an explicit executable path (or a genuine `gp.exe` on
PATH), preserving at most slots 1 and 2. Each has a 300-second wall bound,
300-second user-CPU bound, 1 GiB memory bound, and one-process limit; PARI's
stack cap is 805306368 bytes with `nbthreads=1`. Logs are never overwritten.
The smoke record `runner-smoke.json` deliberately runs Python against GP text to
check Windows Job Object plumbing only. Its child exit 1 is the expected Python
`SyntaxError`; it is explicitly **not PARI** and consumed no attempt slot.

## Reproduction and actual exits

Working directory: `D:\Spaces\Lean\Elkies28-line1`. Interpreter used:

```text
C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe
```

From this directory, with that interpreter as `$py`:

```powershell
& $py research/elkies28-rank/generation/short-class-representation/exact_residual.py
# final run: exit 0; rewrites residual.json only
& $py research/elkies28-rank/generation/short-class-representation/make_gp.py
# final run: exit 0; regenerates attempt.gp; asserts there is no candidate
& $py research/elkies28-rank/generation/short-class-representation/run_gp.py --slot 1
# actual run: exit 2; NO_PARI_EXECUTABLE_NO_ARITHMETIC_ATTEMPT
```

A future replay with a real executable must use, for example,
`run_gp.py --gp D:\actual\path\gp.exe --slot 1`; it must not use bare PowerShell
`gp`. The script's sources and the exact selected ideal data are hashed in
`residual.json`.
