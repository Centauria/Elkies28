# Second genuine localized non-scalar row

## Status

`proof/K28LocalizedRowOne.lean` was fully read by the lead and then replayed with
`lake env lean -j1` from the current source. The actual result was
`ROW_ONE_LEAD_RC=0`. The file `lead-source.sha256` records the source hash before
the replay; a later hash comparison was identical.

The completed declaration is

```
Elkies28.K28LocalizedRowOne.localizedRowOne (χ : Character) :
  Amod.mulVec (characterEvaluation χ) (1 : Fin 149155) = 0
```

The ordinary-prime and literal pivot assertions are also in the source. Their
strict `assert_axioms_only` checks are in the 23-line
`lead-replay.stdout.log`: the first two use precisely
`[propext, Classical.choice, Quot.sound]`; the literal pivot lookup uses `[]`.
Only one harmless `simpa` linter warning is present. The target proof is fresh;
its imports use established dependency caches, not a rebuilt whole project.

## Registered library targets

The exact command was
`lake build K28LocalizedRowOne:leanArts K28PilotCertifiedRowIndices:leanArts K28PilotLocalizedRows:leanArts`.
It completed successfully: `REGISTERED_RC=0`, `ELAPSED_MS=281170`, in
`registered-build-result.txt`. All three target modules were built and their
axiom assertions replayed, including `localizedRowOne` and the two indexed
localized equations. The large dependency transcript remains in the ignored
workspace log; the compact direct replay and result receipt are committed.
This is targeted registry verification, not a fresh rebuild of the entire
project or a claim of new arithmetic generation.

## Semantic content

The source row is actual matrix row 1, with producer input
`a=-14792492632496`, `b=5`. Its signed raw CSR has 23 entries: ten entries at
`SmallNine` rational-prime fibres and thirteen selected retained primes. The
entire norm product includes an extra factor 3 and exponent 3 at 19. All
selected entries have exact raw principal valuation one, not merely odd parity.

`rowOneOrdinaryPrime_eq` uses actual rawData/rawPrime certificates and literal
`FullData.keep` checks. In particular raw 51875 maps to retained 51866. Only
injectivity of this thirteen-prime family is proved, by distinct rational
primes under the ideals; no global injectivity or ordinary class-group
independence is asserted. The finite-support helper does not discard deleted
coordinates. Every nonzero raw entry is accounted for, whether selected or
genuinely small.

Two prior whole-file owner runs returned RC1. They first exposed selected and
outside certificate fixes, and finally only thirteen finite-vector/project
problems at `rowOneEntries_support`. The shipped proof resolves those thirteen
using the proved `keep_eq` and direct `rfl`, without increasing a recursion
limit. `support-probe.lean` independently checked the same exact finite
partition, with a successful standard-three-axiom record. It does not replace
the successful whole-main replay above.

## Actual certified position

`proof/K28PilotCertifiedRowIndices.lean` directly proves

```
certifiedRow 11730 = (0 : Fin 149155)
certifiedRow 57766 = (1 : Fin 149155)
```

It also proves both are non-scalar source rows and are distinct. The direct
source checks and the distinctness assertion use only
`[propext, Quot.sound]`. Its current compact `pilot-row-indices` replay record
has `PILOT_INDICES_RC=0`. The two original index statements are unchanged from
the earlier failed elaborations, which concerned numeral instances and an
auxiliary finite inequality tactic.

`proof/K28PilotLocalizedRows.lean` proves the actual localized equations at
both certified positions and packages exactly these two as
`pilotPositions : Fin 2 → Fin 92618`. This is not a proof for other selected
source rows, not a zero evaluation kernel, and not ordinary modulo-square
generation.

## Scope

The global hypotheses in `K28CertifiedLocalizedRowEndpoint` and genuine
ordinary modulo-square surjectivity remain open. No complete rank theorem,
ordinary class group generation, Smith presentation, exact class number, GRH,
new axiom, `sorry`, `admit`, or `native_decide` is used. The external numerical
pilot is separately committed as `1232cca9`; it was discovery and exact norm
input, not this theorem. The finite-support and sparse localization modules
were validated and committed separately as `db8c3298` and `b79d97b4`.
