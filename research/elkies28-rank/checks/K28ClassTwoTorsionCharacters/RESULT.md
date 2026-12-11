# Status: local-character connector, with explicit arithmetic boundary

## Latest source status

`proof/K28ClassTwoTorsionCharacters.lean` has been rewritten after independent
review identified two invalid intermediate hypotheses:

1. Choosing each candidate `x_i : Rˣ` makes its principal fractional ideal
   trivial, so `(x_i)=J_i²` implies `J_i=1`. The current generators are
   field units `Kˣ`, not integral units.
2. Applying the unit cover to the candidate itself and demanding separation
   between it and the covered unit class is contradictory. The current proof
   applies the cover only to the **unknown algebraic unit** obtained from the
   principal-square-class implication.

The current local-character datum has a subgroup of `Kˣ`, includes every
integral unit, is closed under roots of square members, and carries a genuine
multiplicative map to a finite-field unit group. Its `eval_mul`, `eval_square`,
nonzero evaluation and square-invariance lemmas are proved. The final theorem
cancels only genuine squares and compares the unknown unit with its supplied
unit class. No nonzero `K →+* ZMod p` is assumed.

The main single-file compilation of this local-character source returned exit 0:
UTC `2026-12-11T21:22:30.2368283Z` through `21:22:43.6244809Z`, private receipt
`.scratch/k28-local-residue-20261211-212342/compile.stdout.txt`. This is a
proof-elaboration check, not acceptance of the whole public wrapper or actual
K28 arithmetic input. A separate semantic review is requested against this
version; no older review is being presented as its certificate.

## Actual root-datum maps

`proof/K28ModularFieldEmbedding.lean` constructs four declarations from a
checked root datum: quotient-to-`ZMod p` equivalence, quotient projection as a
genuine ring map, generator-minus-translated-root ideal membership, and
`residueMap_theta`. The quotient uses the datum's `primeIdeal_absNorm`, not a
fabricated cardinal assertion. This component does not yet identify the
external raw weighted-factor evaluations with typed local characters.

## What remains NOT YET

- The full 73,924-row raw HNF replay of the twenty square-ideal candidates;
- actual typed local-character/unit-cover instantiations from the field-root
  and weighted-row data;
- actual ordinary class two-rank 20 or a numerical ordinary class number;
- the unconditional numerical global-index theorem/full odd-primary data in
  Lean, and a terminal kernel equality retaining only original `hrows/hpi`;
- ordinary generation and any normal-form kernel presentation beyond the
  previously completed matrix components.

Nothing here proves `rank_elkies28`. No full-field finite embedding or
integer-unit shortcut replaces the actual arithmetic.

## Replay and historical cache boundary

The current public command is

```text
python -B research/elkies28-rank/checks/K28ClassTwoTorsionCharacters/replay.py --output .scratch/k28-local-character-public-NEW
```

It uses direct standard-library Python 3.12 and native Lean/Lake, no uv, Conda,
shell wrapper or third-party Python dependency. It expands the real sources
with `#print sig`, raw `#print axioms` and `assert_axioms_only`, then checks the
registered focused modules against the pinned import cache.

An earlier public replay of the **old five-declaration interface** completed
UTC `2026-12-11T20:25:12.402731Z` through `20:29:22.0705471Z`, exit 0, at
`.scratch/k28-class-character-public-20261211-202512-323`, associated with
commit `62d0237`. That receipt is historical only and is not a receipt for the
new local-character type or the later residue maps. A later parser replay
incorrectly truncated the dotted `Datum.residueMap` name into `Datum`; that
failure was in the replay generator, not the source proof, and is not used as
an acceptance receipt. The final entry tracks nested namespaces and complete
dotted identifiers, and explicitly imports the audit facility instead of
relying on a source's indirect imports.

The accepted current public replay is recorded in
`.scratch/k28-local-character-public-20261211-213600.txt`, UTC
`2026-12-11T21:34:16.906553Z` through `21:35:17.3494675Z`, outer exit 0. Its
source-audit children returned 0 at 21:34:30.298895Z and 21:34:42.346554Z.
The final focused Lake command returned 0 at 21:35:17.336089Z. The terminal
line is `RESIDUE_CHARACTER_AND_QUOTIENT_MAP_REPLAY_OK [15, 4]`: fifteen local
connector declarations and four actual quotient/labelled-residue declarations.
Raw signatures and raw `#print axioms`, then `assert_axioms_only`, are in the
private `01-source-audit.stdout.txt` and `02-source-audit.stdout.txt`; all use
only `{propext, Classical.choice, Quot.sound}`. The reported direct-child peaks
of about 12 MiB are process-wrapper observations, not a claim of machine-wide
or Lean-worker peak memory. The cache boundary remains as stated above.

The separate completed mathematical review is
`.scratch/k28-residue-semantics-review/report.md`: it rejects both older invalid
interfaces, accepts the final 15-declaration local-character source and its
injection argument, and separately confirms the four quotient-map results.
It also explicitly leaves the datum-indexed local constructor NOT YET. This
conditional connector is therefore not being counted as closing the actual
class-number, rank-20 or global-index nodes.

All receipts, expanded audits, private reviews and build outputs remain under
`.scratch`; no JSON manifests, caches, logs, binaries or native arithmetic
inputs enter the source commit for this conditional component.
