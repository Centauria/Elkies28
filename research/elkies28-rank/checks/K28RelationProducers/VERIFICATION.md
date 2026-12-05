# K28 concrete principal-relation producers

**Scope:** verified actual maximal-order examples and row/model semantics, not a global factor-base presentation, BDF generation, g_S, or the final rank theorem.

Includes `(41)=p0*p9*p32`, `(59)=prime22*prime42*prime58`, and their actual ordinary-class relations with prime cover and $e=f=1$. The translated root/model-change for 59 is explicitly proved in Lean, with raw-root labels `22,42,58` mapped to `49,26,43` according to the exact finite-field substitution (no positional ordering guess).

The non-scalar raw row 16 has exact order one at `prime9` only; it does not belong to the two other accepted 41-primes, and its exact norm rules out `prime9²`. It is not claimed to reconstruct an incorrect raw-root class letter via positions. The numerically reconstructed matrix remains distinct from this future semantic-indexing issue. `raw_row_133646_family` preserves an ordered `Fin 3` family instead of an arbitrary multiset permutation.

The explicit dyadic prime `(2,theta)` has `absNorm=2` and appears exactly once in `(theta)`, yielding the ordinary inverse-class relation. It is used only after genuine maximal-order-ring construction, not mod-h ideal abuse.

Nine files are freshly elaborated by `replay.sh` using the pinned Lean 4.36 and the accepted fixed-67 core cache. The four separate audits print 53 raw reports whose axioms are only `{propext, Classical.choice, Quot.sound}`. `verification/raw-relations.txt` records the literal supplied row/column snippets used above; it is not the whole matrix and not a new global relation payload.
