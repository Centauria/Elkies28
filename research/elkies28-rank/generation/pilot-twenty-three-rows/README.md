# Lead verification: twenty-three finite certified positions

The two-row batches extend the earlier nineteen examples without asserting any universal certified-row theorem, ordinary generation statement, or rank conclusion.

`proof/K28PilotTwentyThreeRows.lean` has a literal `Fin 23 → Fin 92618` position vector. The three exported statements are:

1. for every genuine `Character`, every one of those 23 certified positions has vanishing actual `Amod.mulVec (characterEvaluation χ)`;
2. the actual source at every included position has index `< 133640`;
3. the relation is valid exactly for that finite `Set.range`, not at arbitrary other certified positions.

The independent lead replay returned `PILOT_TWENTY_THREE_DIRECT_RC=0` in **27063 ms**, on source SHA-256 `54018E40B34E15CD673975970F2001488714F403905E9BCFEC8D3EECAD61F565`. All three `assert_axioms_only` statements use only `[propext, Classical.choice, Quot.sound]`; see `lead-replay.stdout.log` and `lead-replay-result.txt`.

The registered dependency-aware build is `K28ResidualRowBatchFour:leanArts K28PilotTwentyThreeRows:leanArts`. Its receipt is kept separately in `registered-build.result.txt`; the large dependency transcript is intentionally not committed.

The earlier batch-two/fifteen and batch-three/nineteen direct and registered builds were also independently checked. Relevant compact records are in `../residual-row-batch-two/LEAD_REVIEW.md`, `../residual-row-batch-three/lead-replay-result.txt`, `../pilot-fifteen-rows/lead-replay-result.txt`, and `../pilot-nineteen-rows/lead-replay-result.txt`.
