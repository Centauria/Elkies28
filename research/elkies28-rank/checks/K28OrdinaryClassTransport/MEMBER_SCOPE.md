# K28 ordinary class-presentation transport

Fresh Lean component for swarm `smxb9nm13`, member `m3`, direction `d8`.

## Proved scope

For any prime family `prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)`, the source
defines its classes and `ordinaryPi` directly with the genuine maximal-order
`classGroupMk`. It transports that family through the accepted ring equivalence
to the normalized-factor integral closure and proves:

* the actual additive class-group equivalence sends corresponding prime classes
  to each other;
* the two free-class maps agree under that equivalence and have **literally
  equal integral kernels** in `ι → ℤ`;
* simultaneous row relations transport both ways;
* `F2Duality.twoSpan` generation is equivalent on the two actual class groups;
* for literal indices `Fin 92638` and `Fin 149155`, all-row relation, mod-square
  generation, and integral row-module exactness propositions are equivalent
  between the normalized-factor and genuine ordinary presentations.

Thus an eventual normalized-factor proof of any of these statements can be
returned to `ClassGroup (NumberField.RingOfIntegers K28Cubic.K)` without an
unnamed replacement class group.

## Explicit non-scope

No full 92,638-prime family is constructed here, and no full row is produced.
No generation, saturation, class-number, rank, or kernel-exactness conclusion is
asserted. The exactness theorem is an equivalence of two open propositions, not
an exactness proof. This component composes with the separate prime, row,
generation, rank, and saturation producers.

## Verification

`./replay.sh` freshly compiles only `src/K28OrdinaryClassTransport.lean`, using
pinned Lean 4.36.0 and a checked 14-entry `LEAN_PATH`. It names the accepted
upstream caches, checks their direct dependency hashes, uses serial `-j1`, a
private `-o`, and external descriptor-9 `flock`. The raw log contains all 19
expanded signatures and original `#print axioms` reports.

Set `REPLAY_OUT` to a fresh directory for another run. `ELKIES28_ROOT` may
override the repository location. Outputs stay in this member directory; the
script never builds the whole tree or modifies canonical sources.
