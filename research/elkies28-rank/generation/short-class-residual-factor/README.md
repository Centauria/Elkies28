# Direct literal-residual factorization: historical failed attempt

This README records the original rejected run and is kept unchanged below for
that history. The later corrected script and the independently replayed,
complete external factorization have their own [lead acceptance
record](LEAD_REVIEW.md) and output in `lead-replay/`. The old rejected
`attempt.*` records below are not substitutes for those later receipts.

## Controlling outcome

**The sole GP process was rejected because of GP syntax errors and dependent
errors. It supplies no accepted arithmetic result, no retained-class candidate,
and no class-membership or nonmembership conclusion.** There was no retry and no
second GP process.

The controlling receipts are:

- [attempt.result.json](attempt.result.json): status
  `REJECTED_RUN_GP_ERROR_OR_UNEXPECTED_WARNING`;
- [rejected-run-audit.json](rejected-run-audit.json): explicitly marks the raw
  factorback marker, factor inspection, retained-label inspection, and complete
  factorization as unaccepted;
- [attempt.stdout.log](attempt.stdout.log) and
  [attempt.stderr.log](attempt.stderr.log): unmodified GP output and errors;
- [attempt.command.txt](attempt.command.txt) and
  [attempt.command.json](attempt.command.json): exact command and resource caps.

The raw output contains `FACTORBACK_EQUALS_LITERAL_R0=1` **before** the syntax
errors. It is diagnostic only, not an accepted factorback certificate. The later
`INCOMPLETE_FACTORBACK=1;factorback=1` text in [status.txt](status.txt) is
contradictory because the malformed guard structure continued after errors. It
must not be read as a successful incomplete experiment either. Exit 24 likewise
does not validate that branch.

## Actual command, exit, timing, and logs

Working tree: `D:\Spaces\Lean\Elkies28-line1`, branch
`local/k28-localized-mod2`, HEAD at inspection
`8e21821ace46f8ba8aab538dee608205f0e89bd1`.

```text
wsl.exe --cd /mnt/d/Spaces/Lean/Elkies28-line1 -- prlimit --as=2147483648 -- /usr/bin/timeout --signal=TERM --kill-after=5 240 /mnt/d/Spaces/Lean/Elkies28-line1/research/elkies28-rank/tools/pari-wsl/root/usr/bin/gp -f -q /mnt/d/Spaces/Lean/Elkies28-line1/research/elkies28-rank/generation/short-class-residual-factor/residual-factor.gp
```

- one actual GP process, one attempt, `nbthreads=1`;
- address-space cap: 2,147,483,648 bytes;
- external oracle wall cap: 240 seconds, TERM then kill-after 5 seconds;
- parent backup cap: 275 seconds;
- actual wall time: 2.2179999999934807 seconds;
- GP/WSL return code: **24**; runner return code: **24**;
- runner status: **`REJECTED_RUN_GP_ERROR_OR_UNEXPECTED_WARNING`**;
- no timeout, parent timeout, launch exception, or retry occurred;
- stderr SHA-256:
  `176409eb082e8825e4db11f42c2b1624970bb09c9eacd7df351bfbe4939b058a`;
- stdout SHA-256:
  `e160430aec0668650682848424bfb118c80913e2c9e1578998135ae13c6b38fd`.

The only permitted stack warnings appeared, followed by disallowed errors. The
first error was:

```text
***   syntax error, unexpected end of file, expecting )-> or ',' or ')':
***   for(ii=1,nF0,
***              ^-
```

There were further `unexpected ')'` and `if(!fb0,` syntax errors and two
`incorrect type in gtos [integer expected] (t_POL)` errors. Under the task
rules, any one of these rejects the run.

## What the script actually attempted

[residual-factor.gp](residual-factor.gp) preserves lines 1--46 of the pinned,
literal-checked
`research/elkies28-rank/generation/short-class-representation/attempt.gp`
exactly. Those lines construct `I0`, the four established degree-one retained
factors, `Pall`, `Rliteral0`, and `R0`, with the exact discriminant, norm,
valuation, square, literal-HNF, and `R0*Pall=I0` guards. The new factor call was
exactly:

```gp
F0=idealfactor(nf,R0);
```

There was no `lim`, no ideal reduction, no `bnfinit`, `bnrinit`,
`bnfisprincipal`, regulator computation, or large class search. The intended
post-factor guards required direct `idealfactorback(nf,F0)==R0`, individual
prime/f_inertia/actual-ideal-norm/exponent inspection, and exact retained-label
HNF equality before exit 23. Those post-factor guards did not execute correctly.

## Raw returned rows: rejected-run diagnostics only

`idealfactor` printed and wrote an `F0` before the errors. The complete raw
object is preserved in [returned-factors.gp](returned-factors.gp), with a
readable row layout in
[returned-factors.pretty.txt](returned-factors.pretty.txt). The textual parser
[audit_rejected.py](audit_rejected.py) found 13 rows. It performed no number-field
arithmetic and launched no GP process.

The following columns are **raw printed fields**, not independently accepted
ideal certifications. In particular, `f` is copied textually from each prime
vector. The required `idealnorm(nf,P)` evaluations never populated the intended
records: [factor-inspection.gp](factor-inspection.gp) is literally
`factorRows0=[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]`.

| row | raw underlying `p` | raw `f` | exponent | actual `idealnorm(nf,P)` | retained exact HNF label |
|---:|---:|---:|---:|---|---|
| 1 | 2 | 1 | 14 | not evaluated | not reached |
| 2 | 3 | 1 | 1 | not evaluated | not reached |
| 3 | 3 | 1 | 1 | not evaluated | not reached |
| 4 | 3 | 1 | 3 | not evaluated | not reached |
| 5 | 5 | 1 | 2 | not evaluated | not reached |
| 6 | 5 | 1 | 2 | not evaluated | not reached |
| 7 | 7 | 2 | 1 | not evaluated | not reached |
| 8 | 11 | 2 | 1 | not evaluated | not reached |
| 9 | 13 | 2 | 1 | not evaluated | not reached |
| 10 | 17 | 1 | 4 | not evaluated | not reached |
| 11 | 19 | 1 | 2 | not evaluated | not reached |
| 12 | 159846942003696835621259 | 1 | 1 | not evaluated | not reached |
| 13 | 61742465429062365078598589 | 1 | 1 | not evaluated | not reached |

No `candidate-*.gp` files were created. No retained-label table lookup or exact
`idealhnf(nf,P)==idealhnf(nf,p,x-translatedRoot)` check was reached. No raw or
retained coordinate is being promoted to a candidate datum. The raw entries
above must not be used to invent either a positive or a negative class result.

## Literal retained-label preparation (not a candidate)

Before the run, [prepare.py](prepare.py) rejoined all **92,621** retained Datum
labels to their actual raw leaves and root declarations, writing
[retained-label-details.txt](retained-label-details.txt). Each row is

```text
[p, translatedRoot, raw, retained, rawRoot, datum, datumSource, rawLeaf]
```

It rechecked every translated/raw root equation and matched all 208 root-module
and 465 raw-leaf hashes against the pinned retained-audit manifest. This was
source/label preparation only; the rejected GP run never reached these labels,
so none is a result of this experiment. No special-column primitive was
injected, and no rational-prime-only identification was used.

## Source and executable hash pins

| artifact | SHA-256 |
|---|---|
| source `short-class-representation/attempt.gp` | `f71470415cc1b62d51995c0271b2f90d1c14a209e5c2adac05304d7c20ffbeab` |
| source `short-class-representation/residual.json` | `6a09f0e6fbf21e2c991050e455b0ff176d5e9188f9b09efcbe76729ac812c12b` |
| source retained Datum labels | `7b6361f43e282a138e2e8044a1c609d39053510eee36901d5b4aeec1ebf15ccd` |
| source retained audit | `42775f749f3b52f666e4cb18aaa1c9ae7700f54338aebcca014062018a427351` |
| retained source-hash manifest | `71d564686862be2f21b240a4f5a02fa14d0b5ff830b4eaada45e87efcda3174b` |
| repo-local WSL `gp-2.17` | `66e8dde557113d01e4172e2589672ce2303c4cac8d4f9a229243d2feea9439bf` |
| executed `residual-factor.gp` | `7a61eb20d4fa19df493e983e41eff52ec4fe1c5d3fdc69489c318f1151b47415` |
| raw `returned-factors.gp` | `eea8841b9da62e22c68198c006a2c4b2e84a5621fd46072cbcb3411d2b12ab2e` |

Additional artifact hashes are in [artifact-hashes.json](artifact-hashes.json)
and [evidence-hashes.json](evidence-hashes.json). Preparation pins are in
[preparation.json](preparation.json).

## Reproduction and mathematical level

[run_once.py](run_once.py) is the exact one-attempt runner and refuses to
overwrite this preserved attempt. In a clean reproduction slot containing the
same pinned sources and no `attempt.*` or result artifacts, from repository
root:

```powershell
python research/elkies28-rank/generation/short-class-residual-factor/prepare.py
python research/elkies28-rank/generation/short-class-residual-factor/run_once.py
```

The second command reproduces the rejected run recorded here; it is not a valid
positive replay. The actual raw logs and the executed GP script remain unchanged.

**Mathematical level: rejected external GP execution only. There is no completed
bounded/incomplete factorization result to adopt and no external exact candidate
to replay. Main lead need not independently replay a positive because none was
obtained.** This run says nothing about ordinary `PiModTwo` surjectivity,
`delta = 0`, rank 28, a `pmax` Lean theorem, nonprincipality, or nonmembership.
