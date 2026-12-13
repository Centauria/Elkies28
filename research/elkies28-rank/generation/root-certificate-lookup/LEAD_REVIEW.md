# Independent acceptance record: structural datum adapter and raw 92942

## 1. What is proof-level Lean

`proof/K28RootDatumAdapter.lean` converts a genuine arbitrary `RootCert` to an ordinary `Datum`, retaining its actual root, model-change, primality and conductor/exponent proofs. It exports:

- `certOfDatum_toDatum : ∀ c, certOfDatum (toDatum c) c.original.isLt = c`;
- `primeOfCert_toDatum : ∀ c, primeOfCert c = (toDatum c).primeIdeal`;
- `toDatum_rawColumn : ∀ c, (toDatum c).rawColumn = c.original.val`.

The translated root uses `(c.t.cast : ℤ)` and the exact `ZMod.intCast_zmod_cast` round trip, not the discarded `%p` hypothesis. The root formula is matched between the identical `K28RawSegment.hEval` and `K28GlobalPrime.hEval`. Constructor congruence is applied only after unfolding `toDatum` and `certOfDatum`; this avoids the failed dependent `cases` simplification on the certificate itself.

The independent whole-file lead replay `adapter-lead.stdout.log` returned `DATUM_ADAPTER_RUNTIME_RC=0`. All three strict `assert_axioms_only` assertions use exactly `[propext, Classical.choice, Quot.sound]`.

## 2. Bounded genuine raw-data bridge

`RootCertificateLookupProbe.lean` verifies that the independently stored compact certificate `RawRoot.cert92672 (253 : Fin 256)` is exactly `certOfDatum K28Z045.datum525`, including the original and translated roots. The selected certificate has actual original index 92942 and rational prime 1202629.

The corresponding exact `ofDatum` is at C464 index 142. Its full rawData membership is transported by genuine raw-tree membership through T00N058, T01N007 and T02N000. Then the proof uses `rawPrime_ofDatum_of_mem` and `primeOfCert_certOfDatum`, not numeric label equality, to obtain the actual prime identity `rawPrime 92942 = primeOfCert cert92942`.

Lead ran this source with explicit OLEan output; `lead-probe.result.txt` has `ROOT_LOOKUP_PROBE_LEAD_RC=0`, and `lead-probe.stdout.log` contains all five standard-three-axiom assertions.

## 3. Precise limit

These checks do not prove universal `Fin 92928 → rawData` indexing or handle the 17 special columns. They do not prove ordinary retained mod-square generation, zero evaluation kernel, the full certified-row family, or the original rank target.

The adapter's registered `K28RootDatumAdapter:leanArts` result is in `adapter-registered.result.txt`; only that record, after actual completion, supplies the named-build result. The large named-build dependency transcript is intentionally not committed.
