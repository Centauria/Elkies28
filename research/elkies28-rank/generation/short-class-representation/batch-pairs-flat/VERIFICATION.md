# Independent replay of the bounded short-pair reduction

## Accepted replay

Lead inspected the output path, source-slicing assertions, raw particle logs and
audit script, then replayed the bounded external arithmetic.  Every one of the
231 unordered pairs of the 22 literal short ideals was reduced exactly.  The
literal defining data has 66 assignments `z00`, `u00`, `I00`, ..., `z21`, `u21`,
`I21`; no replay may omit these declarations when slicing common field setup.

`out/replay2/result.txt` records:

```text
GP_FLAT_PAIR_RC=23
ELAPSED_MS=4625
PARENT_TIMEOUT=0
STATUS_COUNT=231
CLEARED=0
VERIFIED_COMPLETION=1
SUMMARY=PAIR_PASS_COMPLETE attempted=231 cleared=0 FINAL_SUCCESS_MARKER=23
```

The exit marker 23 is a unique command-completion marker, not a mathematical
axiom or a conclusion about class-group generation.

For each pair, the literal input checks certify the existing two ideal-square
and norm assertions, the equality `W=Ii*Ij`, and an exact reduced-ideal
identity `J*alpha=W`.  They then call the bounded PARI/GP
`idealfactor(nf,J,200441)` and demand `F=idealfactorback(nf,F)=J` before
accepting any possible factorization.  All 231 pairs returned `factorback=0`.
No cancelled reductions or parser failures are included in this record.  The
stderr file contains exactly the two expected initial-parisize stack warnings;
all other GP diagnostics are rejected by `verify_pairs.py` and the runner.

`verify_pairs.py` independently got `PAIR_AUDIT_VERIFY_RC=0`.  It checks all 231
pair keys and status flags in canonical order, exact input manifest hashes,
all 66 literal definitions, the emitted reduction and factorback statements,
the expected stderr, and no candidate files.  Its detailed independent output
is `lead-replay-verification.json`; `lead-audit-result.txt` retains the exit
state.  Commands to reproduce are the two bundled Python invocations

```text
python -B replay_pairs.py
python -B verify_pairs.py
```

from this directory, with the repository's extracted GP at the relative path
`../../../tools/pari-wsl/root/usr/bin/gp`.  The host paths are computed from
`Path(__file__)`, not required as fixed absolute Lean dependencies.

## Arithmetic limitation

This bounded certificate did not fully factor any pair-reduced ideal over the
retained bound 200440.  That is only failure to obtain a candidate under the
specified limit.  It is **not** a proof of non-membership, non-principality or
non-surjectivity, and not an ordinary class number or GRH result.  A candidate
would additionally need its true rawDatum and translated-root identification,
proof of `keep` to the retained coordinate, real multiplication/fractional-
ideal equality in the K28 maximal order, and a class-group/pi transport.
Nothing here supplies `Function.Surjective (ordinaryPiModTwo ordinaryPrime)` or
the zero evaluation kernel needed for the original Elkies rank theorem.

## Rejected prior attempts (retained separately)

The earlier `../batch-pairs` GP source has nested-loop parser failures and zero
accepted pairs.  Its apparent candidate files contain literal assignments such
as `J=J`, `F=F`, `alpha=alpha`, `W=W`; they are rejected.  An earlier flat probe
omitted the 66 input declarations and produced GP undefined-symbol diagnostics;
its inapplicable global candidate/status counts were also rejected.  Those
failed probes do not strengthen or replace the actual 231 guarded reductions
above.
