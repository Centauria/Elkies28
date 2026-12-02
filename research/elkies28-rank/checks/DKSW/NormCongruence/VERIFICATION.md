# Coordinator verification: principal-unit congruence after relative norms

## Accepted scope

`smx6e77ht/m6`, direction d2, is accepted for the reusable congruence
`NormDescent.valuation_norm_sub_one_lt_one` and its application to m6's
constructed unit. It is not a proof of classical Brumer–Stark, DKSW, ERH or
rank. The character-weighted roster and integral normalization are still open.

The independent frozen replay completed in **316,371 ms** (including shared
lock waiting). `CyclotomicNormCongruence` and `Inspect` were rebuilt under the
pinned Lean 4.36.0 and standard axioms only: every one of the **five** expanded
signatures and axiom reports uses exactly `propext`, `Classical.choice` and
`Quot.sound`. There is no sorry/admit/custom axiom/native_decide or `sorryAx`.
Cached accepted endpoint and norm-descent inputs are hash-checked, not
represented as rebranded fresh proofs of the upstream source.

## Mathematical checks

* Finite products of principal units are closed under products: rewrite
  `ab-1=(a-1)b+(b-1)` and use valuation `(f_i)=1` when `(f_i-1)<1`.
* The norm is expanded through `Algebra.norm_eq_prod_automorphisms`. The
  conjugate condition is checked at `σ⁻¹ • w`, with the actual semilocal
  valuation compatibility. It is not assumed that the prescribed `w` is
  invariant under the Galois group.
* Nonempty `placesOver` uses the existing `Ideal.nonempty_primesOver`, rather
  than selecting a place by assuming a split prime. `valuation_liesOver` and
  `pow_lt_one_iff` with positive ramification index correctly transport the
  condition back to `K`, including ramified fibres.
* Crucially, the argument concerns `N(u)-1`; it never identifies it with
  `N(u-1)`. There is no additional unramified or complete-splitting input.
* The application preserves the original complex norm, inertia-weighted finite
  valuation and off-$p$ unit on the same constructed unit, and adds the desired
  above-$q$ congruence on every CM intermediate subfield.

## Remaining boundary

The new theorem does not prove the weighted inflated character roster,
conductor/depletion equation or genuine integral absorption of
$2χ(q)^{-1}(c-χ(c)^{-1})$. Nonvanishing when $c≠1$ just permits a possible
normalization argument; it does not supply that integral argument.

Receipts: `Replay.log`, `logs/CyclotomicNormCongruence.log`, `logs/Inspect.log`,
`coordinator.stdout.log`, `NewResults.sha256`, `DependencyObjects.sha256` and
`DependencySources.sha256`. Their terminal receipt is
`M6_CONGRUENCE_REPLAY_OK`.
