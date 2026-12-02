# Independent split/saturated replay

The coordinator independently rebuilt `SaturatedDyadicUnits.lean` from a
source copy identical to the submitted file. Before compilation, all three
accepted R22 dependencies were compared byte-for-byte with the integrated
`../DirectAnnihilation/` sources, and their existing compiled objects were
verified present. Both dictionaries and the original unit statement were
imported from the pinned source build.

The new compile exited 0. Exactly seven principal axiom reports are present:
two coefficient lemmas, split and saturated Euler-reading zero lemmas, and the
two literal endpoint theorems. All lists contain only `propext`,
`Classical.choice`, and `Quot.sound`. The retained
`Independent.review.log` is the separate successful compile. Its terminal
verification output is:

```
SMX5GTN16_M3_REPLAY_OK: 7 standard-axiom declarations; split and saturated literal endpoints.
```

`replay.sh` is the member's reproducible check. It compares all three R22
sources, verifies their pinned hashes, rebuilds only this new module under
the shared lock, and checks the same seven axioms. The endpoint is the original
`ERHLiteratureInputs.DKSWDyadicUnits`, with `1` as a proved witness after all
readings have been proved zero—not a renamed version of the theorem or a unit
input. Its scope is genuinely split/saturated, not nonsplit.
