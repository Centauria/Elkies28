# K28 ordinary semantic/rank bridge (m5, direction 5)

## Proved component

`src/K28OrdinaryRankBridge.lean` uses the genuine ordinary ideal-class group
`Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))` and the literal
`FullData.A : Matrix (Fin 149155) (Fin 92638) ℤ` from the accepted signed CSR
matrix certificate.

For any supplied literal family of maximal-order height-one primes it defines
`ordinaryClass`, `ordinaryPi`, and the direct `ordinaryPiModTwo`. Fresh proofs
establish:

* `ordinaryPiModTwo prime (rawRowModTwo x)` is reduction of `ordinaryPi prime x`;
* an integral ordinary relation gives a relation of its mod-two image;
* `Function.Surjective (ordinaryPiModTwo prime)` **if and only if** the actual
  `F2Duality.twoSpan` of the corresponding ordinary classes is `⊤`;
* the literal reduced-row lattice is exactly the stored matrix row span;
* if the integral class map is surjective and the literal integral rows already
  exhaust its kernel, then their reductions exhaust `ker ordinaryPiModTwo`;
* actual all-row integral relations alone imply
  `finrank (LinearMap.range (ordinaryPiModTwo prime)) ≤ 20`, using only the
  accepted lower bound `92618 ≤ rank`. This bounds the retained span, **not**
  the full class group without a separate surjectivity proof.

The canonical independent replay is `verification/replay2`. Its raw interval
is `2026-12-06T03:49:51Z` to `2026-12-06T03:57:22Z`, with Lean exit code 0
(including time waiting for the shared lock). The imported endpoint
`Elkies28.FinalProof.rank_ge_92618` and all 11 component theorems have 12
standard-only axiom reports in `verification/replay2/axioms.json` and its
original compiler log. (`#print axioms` also reports the imported endpoint,
hence 12 reports for 11 component theorems.)

## Exact boundary

This is not the complete 92,638-prime construction, all-row numerical
valuation proof, retained generation proof, class-number computation, or
integral kernel computation. Those producers are still required before a
literal ordinary two-rank bound can be instantiated. The final implication is
explicitly **integral exactness plus integral surjectivity ⇒ induced F2 kernel
exactness**. It does not prove the reverse and does not infer integral
exactness from mod-two rank/nullity.

The accepted matrix theorem proves only `92618 ≤ rank`, not rank equality.
`FullData.A` comes from `RelationInteger.csr`; `RelationReduced.csr` is the
parity support after original zero-column deletion, not a signed matrix.

## Replay

`bash replay.sh` creates a new `verification/replay` directory, generates the
14-entry pinned `LEAN_PATH` in `.scratch/dk-sw-layer-36/source`, rejects all
`/opt` Lean/Mathlib fallbacks, and freshly elaborates this component with
`elan run leanprover/lean4:v4.36.0`, `-j1`, a private `-o`, and external
`flock 9` on the shared compile lock. It uses the accepted, independently
verified cached dependencies named in `DEPENDENCIES.txt`; it does not rebuild
their accepted upstream packages. Choose a fresh `REPLAY_OUT` under this member
directory to replay again.
