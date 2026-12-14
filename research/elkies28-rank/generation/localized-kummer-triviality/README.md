# Supported Kummer local-global criterion

## Independently accepted component

`proof/K28LocalizedKummerTriviality.lean` is registered in `lakefile.toml` and
was accepted by lead's actual `lake build
K28LocalizedKummerTriviality:leanArts`, returning `RC=0` in 112136.0743 ms.
The target itself was rebuilt in 16 seconds; the other reported dependency jobs
are replay/check activity, not new mathematical claims. The source SHA-256 is
`5B371ECA6E7DE59963C287E77FF9E900BC2DCAFE693EE174332765BB6AF58932`.

Five exported theorems are printed and pass `assert_axioms_only`, each using
only `propext`, `Classical.choice`, and `Quot.sound`. In particular,
`K28LocalizedKummerTriviality.kummerFunctional_eq_zero_iff_isSquare` gives a
global-square criterion for vanishing of the real supported localized
functional, and
`K28LocalizedKummerTriviality.characterEvaluation_ker_eq_bot_iff_kummer_local_global`
turns the genuine evaluation-kernel problem into an explicit local-square to
global-square criterion for supported Kummer field units.

The actual final repair supplies the required obvious-once-read explicit carrier
argument in `ClassRankMatrix.modTwoQuot _ (ordinaryToSmall z)`. This makes the
transport use the same quotient map as the independently verified
`K28LocalizedKummerFunctional.kummerFunctional_modTwoQuot_ordinaryToSmall`.
The earlier failed triviality replay and local coercion probes are not used as
acceptance evidence.

## Boundary

The local-global proposition on the right of the equivalence remains an actual
arithmetic obligation, not an additional new assumption and not a proved fact.
The theorem supplies no ordinaryPiModTwo surjectivity, ordinary generation,
unit/class separation, complete certified localized row family, or original
rank equality.

Only proof source, the lake registration and compact documentation are intended
for this component's Git checkpoint. Replay text logs and local test probes stay
out of the commit under the session-specific file-selection policy.
