# D8: actual class-level localization compatibility

## Result

The previous SmallLocalization package proved equality of class-group two-ranks,
but did not identify the deletion/reinsertion equivalence on ideal classes.  That
left the numerical restriction dictionary without a justified class-level
transport.  I found no counterexample to the proposed map; instead I compiled
the missing compatibility operation.

`K28LocalizationCompatibility.lean` proves:

* `integerExtension_comp_extendedHom` and `integerExtension_extendedHom`: the
  inclusion-induced localization is `ClassGroup.extendedHom`, compositionally,
  on every class.
* `redundantPrimeClassGroupEquiv_extendedHom`: the redundant-prime equivalence
  is that actual extension map, not an arbitrary equivalence used only for rank.
* `smallResidueSixClassGroupEquiv_extendedHom` and
  `smallResidueSixClassGroupEquiv_comp_extendedHom`: the exact K28 three-step
  compatibility square on `FactorIntegers` and `FactorField`.
* `withoutResidueTwoClassGroupEquiv_extendedHom`: compatibility for all three
  deletion/reinsertion steps before the set cast.
* `withoutResidueTwoClassGroupEquiv_extendedHom_original` and its actual K28
  specialization
  `smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom_original`:
  after the existing `insert_residueTwo_without` equality, every extended class
  is sent to the extended class in the original localized ring.  The consumer
  explicitly instantiates this at `v.classGroupMk` for an arbitrary
  `v : HeightOneSpectrum FactorIntegers`.

There is no premise of ordinary presentation exactness, `hgen`, BDF generation,
an analytic theorem, `smallDual`, or dimension W.  The constants `smallBadPlaces`
are the existing literal normalized-factor fibre; no replacement class group or
alias is introduced.  The existing equality `smallBadPlaces_eq_smallPlaces`
identifies it with D3's `smallPlaces`.

This supplies class/object normalization, not `g_{S0}=15`.  The still-missing
mathematical input is an actual identification of the ordinary dual-coordinate
quotient (including its presentation/exactness) with the numerical small-dual
model.  No `hg`, ordinary exactness, `g_S`, or final rank theorem is asserted.

## Fresh compilation and dependency status

Command: `bash run_checks.sh` from `.ultramath/smxaszk7i/m6/`.

Final completed run began `2026-12-05T19:40:47Z`, ended
`2026-12-05T19:41:11Z`, took 24 seconds.  Both producer and consumer exited 0.
The two modules were compiled serially with `-j1`, private `-o` files, and
`flock 9` on `.scratch/dk-sw-layer-36/compile.lock`.

The producer and consumer were freshly elaborated.  Accepted
`small-localization-replay-v1`, `large-ramified-replay-v1`, and
`review-real-sign-fixed-v2` caches were adopted read-only; none was rebuilt.
The base path was obtained with `env -u LEAN_PATH ... lake env printenv
LEAN_PATH` in `.scratch/dk-sw-layer-36/source`, has exactly 14 entries, includes
vendored class-field theory, and has no `/opt` Lean or Mathlib entry.  The run
uses `leanprover/lean4:v4.36.0` at commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.  Exact environment, commands, raw
logs, timestamps, and exit codes are under `logs/`.

`logs/K28LocalizationCompatibility.log` contains expanded `#print sig` output;
`logs/Consumer.log` independently imports the produced `.olean`, prints every
`#check @`, and tests the arbitrary-prime-class instantiation.  Every raw
`#print axioms` report in both final logs is exactly within
`{propext, Classical.choice, Quot.sound}`.  No `External.*` assumption is used.
The final source scan rejects sorry/admit/native_decide/custom axioms, opaque,
unsafe, extern/implemented_by, and `sorryAx`.

## Final hashes

* producer source `K28LocalizationCompatibility.lean`:
  `03022efdab211118b7554246c3548820249be95616444340cd1fe9ba9f9fc6bc`
* consumer source `Consumer.lean`:
  `d82adc884c62caaace9774068e947df083d261fc28a0e4d1e0dc793fe807b139`
* runner `run_checks.sh`:
  `5e6d037c377a1cc65508b1b4e2ea2b9bcc35364f22dbd92f0f05e61591f2ef66`
* producer artifact:
  `db7f26a5a164806c854ba61cede5a28648f6281d388a152d345c37543678fcda`
* consumer artifact:
  `0cc4605f03973bc73bddc11805f6c2a756de1c727beaa772489fad9569c2043c`
* adopted direct `K28SmallS0Bridge` source/artifact hashes are recorded in
  `logs/adopted-inputs.sha256`.

`Receipt.sha256` hashes immutable sources, final artifacts, completed logs, and
environment/status metadata, not the evolving console transcript.
