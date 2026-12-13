# Verified completion record: eleven finite localized positions

`proof/K28PilotElevenRows.lean` collects the previous seven proven positions
and the four newly accepted batch-one positions. It is a finite `Fin 11`
wrapper, not a result for the full certified non-scalar family.

The exact position vector is `11730, 57766, 4720, 83418, 83436, 83419, 83421,
83437, 83438, 83439, 83440`. Each of the eleven source indices is proved to be
below 133640 via its literal source-row identity. The genuine
`characterEvaluation` equation is proved on exactly those positions.

- `lead-replay-result.txt`: `PILOT_ELEVEN_LEAD_RC=0 ELAPSED_MS=20041`.
- `lead-replay.stdout.log`: three theorem signatures, standard-three-axiom
  assertions, and their corresponding `#print axioms` outputs.
- `registered-build.result.txt`: `REGISTERED_BATCH_ONE_AND_ELEVEN_RC=0`.
  This actual registered build includes `K28ResidualRowBatchOne:leanArts`.
  Its local dependency output repeats all 12 batch and 3 wrapper audits and
  ends `Build completed successfully (26229 jobs)`.

The long registered-build dependency log is deliberately not included in
Git; the short lead replay signatures and receipt retain the independently
verified results. No ordinary mod-square generator, whole row-family, zero
localized defect, or unconditional Elkies rank theorem is asserted here.
