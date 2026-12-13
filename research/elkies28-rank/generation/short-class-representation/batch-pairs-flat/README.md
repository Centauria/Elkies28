# Literal guarded pair replay: bounded negative only

## Outcome and exact scope

The lead regenerated all 231 unordered pairs of indices `0..21` and replayed
their explicit short-ideal products using the repository-local PARI/GP
2.17.3 executable. The accepted replay completed in 4625 ms with marker 23:

```text
PAIR_PASS_COMPLETE attempted=231 cleared=0 FINAL_SUCCESS_MARKER=23
STATUS_COUNT=231
CLEARED=0
VERIFIED_COMPLETION=1
GP_SCRIPT_SHA256=4417b47800ad3969c5c1b89f74383511108453f050d09a4294871dcae8b2559a
```

The receipt is [out/replay2/result.txt](out/replay2/result.txt), and the GP final
status is [out/replay2/summary.txt](out/replay2/summary.txt). **No pair cleared.**
This is level 1, exact external arithmetic discovery. It is not a Lean theorem,
an unconditional class membership result, a negative class-group proof, or an
ordinary-modulo-two generation theorem.

## Literal source correction

The earlier flat-call control path was invalid: its prefix did not contain the
`z,u,I` definitions, and GP treated undefined identifiers as formal variables.
That run's placeholder outputs are retained only for diagnosis and were never
accepted. The pair harness in `batch-pairs/` also retained two rejected loop
runs, with zero traversed pairs. None of those is an arithmetic negative or a
candidate.

For the present run, [replay_pairs.py](replay_pairs.py) requires exactly 66
literal assignments copied from the audited canonical `batch/attempt1.gp`, and
checks in order, for every index `0..21`:

```gp
zXX=(...);
uXX=(...);
IXX=idealhnf(nf,zXX,uXX);
```

All 66 appear before the `Z`, `Is`, and `Norms` arrays. It also checks the three
source-file hashes in the parent manifest, the NF polynomial discriminant and
`B0=matid(3)` guards in the copied initialization, actual expected ideal norms,
the tested `failcheck` guard, and the non-existence of the output directory.
No placeholder `J=J`, `F=F`, `alpha=alpha`, or `W=W` is certified here.

The output file name in [pairs-flat.gp](pairs-flat.gp) is repository-relative;
absolute machine paths are explicitly rejected by the generator. Only the
execution command translates the local executable and input file to WSL form.
The independently checked source is therefore reproducible on a new checkout
with the separately ignored, pinned GP runtime.

## Guards actually executed

For each pair `i,j`, before its status can be written, its generated GP code
must pass the two literal square checks
`I_i^2=(z_i)` and `I_j^2=(z_j)`, both known norm checks, and:
`W=I_i I_j`; `(J,alpha)=idealred(nf,[W,1])`; and `J*alpha=W`. The guarded factor
`F=idealfactor(nf,J,200441)` must satisfy factor-back equality `F==J`. Each
returned prime has its norm and residue-degree-one conditions checked, as well
as rational primality, before a candidate could be accepted. Failure means only
that this bounded candidate/reduction did not provide a complete retained
factorization. Any unfactored residual remains unresolved; it is not declared
prime or absent.

The GP source has no loops, `bnfinit`, `bnfisprincipal`, GRH toggle, class-group
or regulator computation. There is one process, a 2 GiB address limit and a
180-second external timeout. Its stdout is the expected basis and discriminant,
then exactly the 231 `PAIR_CHECKED i=i j=j` records in canonical order, and the
final complete marker. Stderr has exactly the two expected PARI stack warnings;
any other diagnostic invalidates a candidate and the negative completion.

[verify_pairs.py](verify_pairs.py) independently reads every status, enforces
all six source-certificate flags and factor flags, checks the 66 definitions,
231 ordered output records and actual GP source calls, and records all per-pair
status hashes and reduced ideal norms in
[lead-replay-verification.json](lead-replay-verification.json). Its replay
output is [verification.stdout.json](verification.stdout.json).
`status-20-21.txt` is the intentionally inspected final status. No candidate
file exists in the accepted replay.

## Remaining mathematics

Even a fully cleared candidate would still need an explicit proof of the
ordinary ideal class relation, exact `Datum` roots (not a raw/translated-root
mix-up), real `keep` images, and ordinary/class-group transport. None has been
supplied here. Consequently these calculations do not change the two remaining
global inputs in the localized route: the full real certified non-scalar
relations and genuine ordinary square generation (or genuine zero localized
evaluation defect).
