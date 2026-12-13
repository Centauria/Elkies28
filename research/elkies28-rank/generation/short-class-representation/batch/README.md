# Exact bounded reduction batch: all 22 literal short ideals

## Actual status

**`0/22 reduced ideals cleared`.** Zero-based indices `0,1,...,21` were all
attempted in GP attempt 1. No fully cleared candidate was found. This is
external arithmetic discovery, **not a Lean proof**, and it does not establish
ordinary square generation.

The negative bounded result is not a proof of nonmembership, nonprincipality,
failure of `ordinaryPiModTwo` surjectivity, or any class-group/generation
conclusion. In particular, `idealred` followed by a bounded partial
`idealfactor` does not exhaust possible representatives or prove that an ideal
is nonprincipal.

## Exact calculation and outcome

The generated [attempt1.gp](attempt1.gp) uses the fixed `nfinit([h,discPrimes])`
transport from the lead's verified single-row script. It asserts the expected
field discriminant and `B0 = matid(3)` for `(1,theta,eta)`. For every literal
row `(z,u)` it independently performs:

1. `I = idealhnf(nf,z,u)`;
2. exact equality `idealpow(nf,I,2) = idealhnf(nf,z)`;
3. exact `idealnorm(nf,I)` comparison with the previously verified square norm;
4. exactly one extended `idealred(nf,[I,1])` returning `J,principalPart`;
5. exact equality `idealmul(nf,J,principalPart) = I`;
6. exactly one `F = idealfactor(nf,J,200441)`; and
7. the sole clearance test `idealfactorback(nf,F) == J`.

The tested fatal guard is `failcheck`, which prints `LOUD_FAILURE` and exits 1;
there is no `abort`, `iferr`, BNF/class-group/regulator computation, or GRH
work. The distinct marker 23 means only that the requested arithmetic batch and
its output assertions completed. It is not a generation-success marker.

Attempt 1 returned GP process status **23** in **1,781 ms**, with the final
file summary:

```text
BATCH_COMPLETE attempted=22 cleared=0 FINAL_SUCCESS_MARKER=23
```

All 22 row statuses record successful square/norm/extended-reduction assertions
and `factorback_equals_J=0`. The [stdout log](out/attempt1/stdout.log) has the
expected basis and discriminant followed by `BATCH_ROW=0` through
`BATCH_ROW=21`; the [stderr log](out/attempt1/stderr.log) contains only the two
expected PARI stack warnings. The [result receipt](out/attempt1/result.txt),
[summary](out/attempt1/summary.txt), and
[independent output audit](out/attempt1/verification.json) agree. No second GP
attempt was run.

### Independent lead replay

The lead inspected `attempt1.gp`, the literal generator, all 22 input-square
norm derivations and the output validator, then generated and executed a new
slot 2 using [run_attempt.py](run_attempt.py). Its actual
[result](out/attempt2/result.txt) is marker 23, elapsed **3656 ms**, no parent
Python timeout, and the same exact count `0/22 reduced ideals cleared`.
The [audit](out/attempt2/verification.json), made with
`verify_outputs.py --slot 2`, checks every expected status, output hash and
absence of a candidate file. This is an independent exact-arithmetic replay;
status 23 alone is not an ordinary generation result.

The canonical generator now writes GP outputs relative to the repository root,
which is the runner's actual GP working directory. The lead compared the
path-local first generated script with the portable replacement: **only that
output-path prefix changed**. Literal rows and constants agree with the fresh
slot-2 manifest. [The source audit](../batch/lead-source-audit.stdout.log) and
[canonical 22-row verification](lead-original-output-verification.stdout.log)
record these checks. No local binary is committed.

Per-row evidence is in `out/attempt1/status-00.txt` through
`out/attempt1/status-21.txt`. Each text file contains the row index, the three
successful exact-check flags, the exact factorback Boolean, and the reduced
ideal norm. No `candidate-*-J.gp`, `candidate-*-F.gp`, or
`candidate-*-principalPart.gp` files were created because no row cleared.

## Literal input verification

[make_batch.py](make_batch.py) reads the actual `constants_and_rows(indices)`
API from the prior discovery implementation with all indices `0,...,21`. It
checks every row's norm independently using both the multiplication-tensor
polynomial and the exact theta-power-basis resultant, and checks that the ideal
norm is the exact square root of `abs(N(z))` matching `all22.json`.

For row 0 it additionally checks the literal `z,u` against the lead's
`residual.json` and the literal polynomial encodings against the existing
verified `attempt.gp`. The full selected triples, norm values, constants, and
input hashes are retained in [manifest-attempt1.json](manifest-attempt1.json).
The batch reduces each full short ideal `I` directly; it does not reuse the
lead's row-0 residual ideal `R` from stripping four retained prime factors.

## Bounds and runtime

[run_attempt.py](run_attempt.py) records the actual invocation in
[command.json](out/attempt1/command.json): repository-local unpacked GP (Windows
path resolution selected its `root/usr/bin/gp-2.17` symlink target),
`prlimit --as=2147483648`, external `timeout --signal=TERM --kill-after=10
240`, `gp -f -q`, `nbthreads=1`, a 256 MiB initial stack and a 768 MiB maximum
stack. Only one GP process was used, and only attempt slot 1 was consumed. All
retained outputs are small text files; no binary data was generated.

[verify_outputs.py](verify_outputs.py) independently checks all 22 status files,
the summary, receipt, log hashes, per-row script operations, absence of cleared
candidates, and the exact `0/22` outcome. Process exit statuses alone are not accepted as arithmetic evidence.

## Unneeded candidate mapping on this run

Because no candidate cleared, there are no factor labels to map and no new
ordinary representative claim. Any future fully cleared candidate still
requires the complete raw-label/keep audit before use: degree-one roots must be
matched to actual source `Datum` declarations with their `translatedRoot`,
actual `rawColumn`, and independently decoded `keep`; small rational primes
require the actual `smallPlace` semantics, with no assumption that a raw column
can be deleted as zero.
