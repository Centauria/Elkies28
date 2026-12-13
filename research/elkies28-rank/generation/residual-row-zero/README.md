# Residual row zero: actual source row 34672

## Result and scope

`proof/K28LocalizedResidualRow.lean` proves one genuine residual-side localized
source-row relation and its equation at the corresponding certified position.
It is not a global rank theorem, a family of relations, a generation result, or
a scalar-tail argument.  The backup source row 31408 was not needed or tested.

The source row is **34672**, hence non-scalar by `34672 < 133640`.  The exact
Lean-certified lookup is residual slot zero at position `83418 = 83418 + 0`.
The theorem is unconditional with respect to any remaining global hypotheses.

## Actual input and exact arithmetic

There is no `proof/RelationInput.txt` in this worktree.  The actual metadata file
is `research/elkies28-rank/data/RelationInput.txt`.  Its line **34673** (source
index plus one) is:

```
[-6220069540463, 4,
 797981850114696219155240660714331951745743671720072157,
 16005781792000]
```

Thus the relation proof uses `a = -6220069540463` and `b = 4`.  The actual
integral scaling is the existing verified definition
`K28RowSixteen.scaledRaw a b`, using `K28Cubic.c1 = 64023127168000`; the fourth
metadata literal is retained in `discovery.json`, not silently substituted for
that global model-change constant.

The algebraic norm is positive.  Its absolute value `residualZeroNormNat` has the
complete factorization recorded in the proof and in `discovery.json`:

```
2^22 * 3^1 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 * 19^2 *
281^2 * 307^1 * 821^1 * 2551^1 * 5147^1 * 30431^1 *
98369^1 * 110749^1 * 114571^1 * 240047^1 * 275183^1 * 405701^1
```

Division by precisely the primes carried by decoded support leaves remaining
cofactor 1, and their factor product equals the absolute norm.  Lean proves the
actual `Algebra.norm` identity and the ideal-span `absNorm` identity.

### Complete decoded support

There are exactly 20 nonzero raw entries, 8 SmallNine entries and 12 selected
entries.  There are no deleted nonzero coordinates and no unclassified entries.

The 8 bad/ordinary small coordinates `(raw, below(rawPrime), signedCoefficient)`
are:

```
(1,2,-8), (3,3,1), (6,5,-3), (8,7,-2),
(9,11,-1), (10,13,-2), (12,17,-2), (13,19,-1)
```

Each is certified by actual raw-data evaluation, primality, and SmallNine
membership.  These entries are not discarded or redefined to be zero.

The 12 selected rows
`(raw, retained, rationalPrime, signedCoefficient, rawPrincipalExponent)` are:

```
(65,65,281,2,2)
(67,67,307,1,1)
(158,158,821,1,1)
(371,371,2551,1,1)
(674,674,5147,1,1)
(3264,3264,30431,1,1)
(9435,9435,98369,1,1)
(10486,10486,110749,1,1)
(10795,10795,114571,1,1)
(21242,21242,240047,1,1)
(24051,24051,275183,1,1)
(34150,34150,405701,1,1)
```

In particular, raw coordinate 65 genuinely has valuation/coefficient **2**; the
proof uses an explicit `residualExponent` vector rather than an all-ones lemma.
The selected primes are pairwise distinct.  Finite ordinary-prime injectivity
is proved by equality of underlying rational primes, not global raw-prime
injectivity.  Every retained/raw lookup above was checked individually through
`FullData.invCode` and `FullData.keep`; no general raw=retained identification
is assumed.

The exact datum names and leaves, congruences, root checks, non-divisibility of
`b`, norm divisibility/exact-power checks, source hashes, and all 20 signed CSR
fields are in `discovery.json`.  `discover.py` decodes one CSR slot and its one
residual-table slot.  It reads only requested raw-column coordinates and does
not materialize a full matrix, full rawData array, full keep array, or GF(2)
computation.  `emit_lean.py` is self-contained and reads no existing row proof.

## Actual Lean theorem signatures

Namespace: `Elkies28.K28LocalizedResidualRow`.

```
residualZeroOrdinaryPrime_eq : ∀ (i : Fin 12),
  ordinaryPrime (residualZeroRetained i) = (residualZeroDatum i).primeIdeal

localizedResidualRowZero : ∀ (χ : Character),
  Amod.mulVec (characterEvaluation χ) (34672 : Fin 149155) = 0

certifiedRow_83418 : certifiedRow (83418 : Fin 92618) = (34672 : Fin 149155)

localizedResidualRowZero_at_certifiedIndex : ∀ (χ : Character),
  Amod.mulVec (characterEvaluation χ) (certifiedRow (83418 : Fin 92618)) = 0
```

The proof of `certifiedRow_83418` reduces to the literal equation
`KrylovData.residualRow 0 = 34672`, discharged by `decide +kernel`.

## Actual whole-file checks and axioms

Exactly three targeted whole-file executions were used.  Each was `-j1` and had
an explicit `-o .lake/build/lib/lean/K28LocalizedResidualRow.olean` argument.
The final command was:

```
lake env lean -j1 -o .lake/build/lib/lean/K28LocalizedResidualRow.olean \
  proof/K28LocalizedResidualRow.lean
```

Receipts:

| Attempt | RC | Seconds | Reason |
|---|---:|---:|---|
| 1 | 1 | 82.844 | only the top norm computation needed `linearNorm` unfolding |
| 2 | 1 | 69.193 | the same norm computation also needed `residualA`, `residualB` unfolding |
| 3 | **0** | **68.921** | complete file and all axiom assertions passed |

See `lean-attempt1.log`, `lean-attempt2.log`, `lean-attempt3.log` and the three
`*-result.txt` receipts.  Attempt 3 is authoritative for the final source; no
success is claimed from earlier runs or from source presence alone.  The only
remaining diagnostic is a harmless unnecessary-`simpa` linter warning in the
constant `c1` factor proof.

Final `assert_axioms_only` and `#print axioms` both verify:

- `residualZeroOrdinaryPrime_eq`: `[propext, Classical.choice, Quot.sound]`;
- `localizedResidualRowZero`: `[propext, Classical.choice, Quot.sound]`;
- `certifiedRow_83418`: `[propext, Quot.sound]`;
- `localizedResidualRowZero_at_certifiedIndex`:
  `[propext, Classical.choice, Quot.sound]`.

There is no `sorryAx`, `sorry`, `admit`, or `native_decide` in the finished
certificate.  The generated source exactly passes `emit_lean.py --check`.

## Stable artifacts for independent replay

- `proof/K28LocalizedResidualRow.lean`, 21118 bytes, SHA-256
  `c9cc47642192dfffec8a07db23a2ab07497bd6b0c7f35eb2280c1e64e2c93a42`.
- `.lake/build/lib/lean/K28LocalizedResidualRow.olean`, 2928072 bytes, SHA-256
  `37bb5715067f445f15d8c85d95a7c46e8c6efb0ac571d5787216e852fe7bc6bc`.
- `discovery.json`, SHA-256
  `8cdef3259a5bfb814d06b3c6fac5d6e5a3f013a11c8a444834e4f97277d2aaa8`.
- `artifact-hashes.txt` repeats these hashes and sizes.
- `emit-check.log` confirms that the final proof is byte-for-byte the generator's
  rendering.

No lakefile, route-A file, profile/tool, existing proof, or existing scratch
source was modified by this residual-row task.  No git commit was made.
The delegating lead subsequently completed that independent adoption. The exact
source with SHA-256
`c9cc47642192dfffec8a07db23a2ab07497bd6b0c7f35eb2280c1e64e2c93a42`
was replayed with explicit OLean output; `lead-replay.stdout.log` records
`RESIDUAL_LEAD_RC=0` and all four strict standard-three/pure-literal axiom
assertions. The initially quoted reference hash in the receipt was corrected by
independently recomputing the source hash in `lead-source-hashes.json`; it was
not a semantic source discrepancy. The producer's `emit_lean.py --check` also
passed, and `research/elkies28-rank/generation/residual-row-probe/probe.stdout.log`
confirms 34672 is residual slot zero.

The lead added `proof/K28PilotFourRows.lean`, with positions
`![11730,57766,4720,83418]`, and independently compiled it. The named build

```text
lake build K28LocalizedResidualRow:leanArts K28PilotFourRows:leanArts
```

returned `REGISTERED_RESIDUAL_RC=0 ELAPSED_MS=186828`; see
`registered-build.result.txt`. The residual proof's four axiom checks and the
three wrapper checks all passed in that registered build. The original
no-other-hypothesis statement is retained and four cases, no larger family,
are proved. `pilot-four.stdout.log` is the separate direct wrapper replay.

This appendix is the lead validation record; the child task itself did not
commit. The residual-side row data workers' first-32 literal table begins
34672, 31408, 139758, 89675 and nonzero-source position keys use that actual
`ResidualRow.lean`, not an earlier erroneous provisional label summary.
