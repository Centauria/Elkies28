# Actual K28 arithmetic above 17, with normalized-factor transport

## Result

`K28SeventeenTransport.lean` constructs two genuine primes of the **full**
maximal order `𝓞 K28Cubic.K` above 17. The Kummer generator is the accepted
integral element `IntermediatePrimes.delta`; no nonmaximal order occurs.
The modular column/root convention is explicit:

* `Qr = X + C 4` is the repeated factor;
* `Qs = X + C 9` is the simple factor;
* `deltaPoly mod 17 = Qr * Qr * Qs`.

The constructed primes `w` and `u` satisfy, with these respective factors,
`w_eq_span`, `u_eq_span`, inertia degree one, and ramification indices two and
one. `primesOver_eq_pair` proves that they exhaust the maximal-order fibre,
and `span_eq_ramified_sq_mul_simple` proves

```lean
Ideal.span {(17 : 𝓞 K28Cubic.K)} = w.asIdeal ^ 2 * u.asIdeal
```

Consequently `classGroupMk_ramified_sq_mul_simple_eq_one` proves
`w.classGroupMk ^ 2 * u.classGroupMk = 1`.

The second part transports these same objects to the literal
`FactorRingTransport.FactorIntegers` as `Factor.fw` and `Factor.fu`. It proves:

* `Factor.fibre_eq_pair`: every normalized-factor height-one prime whose
  `under (𝓞 ℚ)` is the literal rational place 17 is exactly `fw` or `fu`;
* `Factor.fibre_subset_smallPlaces`: this entire fibre belongs to the literal
  `LargeRamifiedFactorCover.smallPlaces`;
* `Factor.factor_class_relation`: the exact transported relation
  `fw.classGroupMk ^ 2 * fu.classGroupMk = 1`;
* `Factor.simple_mem_twoSpan_empty` and `Factor.twoSpan_insert_simple`: the
  simple class is redundant modulo squares, without any generation or
  exactness hypothesis;
* `Factor.small_extendedHom_relation` and
  `Factor.small_simple_mem_twoSpan_empty`: the same arithmetic after
  `ClassGroup.extendedHom` to the literal small-localized class group.

This is a directly consumable D4 fibre/class normalization. In particular,
D3 can use `fibre_eq_pair` to identify an actual small-dual row over 17 and
use `small_simple_mem_twoSpan_empty` to remove the simple class from a genuine
square-class presentation once that presentation has separately been proved.

## Verification performed

The toolchain was `leanprover/lean4:v4.36.0`, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. `env -u LEAN_PATH lake env
printenv LEAN_PATH` in `.scratch/dk-sw-layer-36/source` yielded the required 14
base entries. No `/opt` Lean or Mathlib entry was used. Private `-o` outputs
were written under `out/`; compilations were serialized with fd 9 and `flock`
on `.scratch/dk-sw-layer-36/compile.lock`.

Freshly rebuilt from byte-identical copies of tracked source:

* `LocalizedClassInterface.lean` (3 seconds, exit 0);
* `IntermediateFibres.lean` (3 seconds, exit 0);
* `K28SeventeenTransport.lean` (final replay 7 seconds, exit 0).

Adopted dependencies, explicitly not represented as fresh builds here, are the
already accepted caches `small-localization-replay-v1`,
`large-ramified-replay-v1`, and `review-real-sign-fixed-v2`. The latter provides
older fixed-67 interfaces only. No 67- or 1351-module replay was run.

Raw final output is in `logs/K28SeventeenTransport.log`; direct-dependency
output is in `logs/IntermediateFibres.log` and
`logs/LocalizedClassInterface.log`. `logs/seventeen.command.txt` retains
commands-environment metadata, timestamps, exits, and wall times.
`logs/final-sha256.txt` records the final source and artifact hashes.

Every retained theorem named by `#print sig` in the producer has raw
`#print axioms` output exactly in `{propext, Classical.choice, Quot.sound}`.
There are no `External.*` dependencies, `sorryAx`, `native_decide`, new axioms,
or content-bearing new `Fact` packages.

## Exact remaining object

This does **not** prove `g_S0 = 15`, ordinary-class generation/exactness, or
`hg`. The remaining transport input is an actual `Fin 17` family of retained
normalized-factor small primes, with every small-dual row identified with its
fibre/class decomposition and with the ordinary presentation exactness proved
separately. The new declaration above supplies the complete 17-fibre and its
simple-class stabilizer, but does not supply the other fibres or presentation
exactness. No claim about `dim W` is made or used.
