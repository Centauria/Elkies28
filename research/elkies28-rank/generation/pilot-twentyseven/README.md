# Verified twenty-seven-position localized row component

`proof/K28PilotTwentySevenRows.lean` exposes `pilotTwentySevenPositions : Fin 27 → Fin 92618`, whose last four entries are the newly proved positions 83455–83458 from residual slots 37–40, inherited from the twenty-three previous positions.

The named build of `K28ResidualRowBatchFive:leanArts` and `K28PilotTwentySevenRows:leanArts` succeeded in 275879.3419 ms. Its source hashes are `94989621DF4CE15B43781E87BA9A28A023E524BAE799819AA1A45FD9E41FD4F6` and `7077A2F0A455773E085ABF8B93C19AF9403CCE465C214E30C60AA26086E18111`.

The three exported consumer assertions, `localizedRows_at_pilotTwentySevenPositions`, `pilotTwentySevenPositions_nonScalar`, and `localizedRows_on_pilotTwentySevenRange`, each passed strict checks using exactly `propext`, `Classical.choice`, and `Quot.sound`.

This restricted range has only twenty-seven concrete entries. It does not instantiate the whole `K28CertifiedRowRelations.certifiedNonScalarLocalizedRowRelations`; all remaining row arithmetic and genuine ordinary square generation remain separate substantive work. No validation `.txt` receipt, compiled binary, dependency transcript, or rejected trial is included in this component commit.
