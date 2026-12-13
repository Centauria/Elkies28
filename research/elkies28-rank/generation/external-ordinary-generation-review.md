# External ordinary-generation review: audit, not proof

Status: external mathematical advice, checked against this repository. No external
response is a Lean theorem or an arithmetic input. The original exact rank objective
remains open.

The first advisory session (`chat-845202961f`) eventually produced a completed
response after its initial tool-only partial turn. Its useful conclusion is that no
new proof of ordinary modulo-square generation was found. It agrees that a lower
bound for the ordinary two-torsion and a bound on the retained image in an
unknown ambient group cannot imply surjectivity. A proper 20-dimensional image
in an ambient space of dimension at least 21 is an explicit countermodel.
This is the same obstruction recorded in `rejected-ordinary-dimension-reductions.md`,
not a new arithmetic theorem.

## Claims not accepted

1. The review's discussion of possible non-splitting at real places is not
   applicable to the ordinary quadratic class characters used here. The actual
   `proof/K28QuadraticInfinity.lean` proves
   ```lean
   K28Backward.galoisQZOfClassCharacter_complexConj
   ```
   from the complete principal-idele sign law, with a prescribed real sign.
   Its statement is precisely that the constructed Galois character takes every
   complex conjugation to zero. No extra narrow-class adjustment is substituted.
   A fresh registered build of `K28QuadraticInfinity:leanArts` returned zero;
   the final target was built and its precise signature was printed. The separate
   [InfinityCharacterAudit.lean](InfinityCharacterAudit.lean) then returned zero
   in `13713` ms and proved that the theorem uses exactly the standard three
   axioms. The actual check is
   `assert_axioms_only K28Backward.galoisQZOfClassCharacter_complexConj`; this
   unqualified command is the syntax provided by
   [AxiomCheck.lean](../../../proof/K28Audit/AxiomCheck.lean). Rejected query
   forms using a term-style `@` or a namespace-qualified command were not
   accepted as proof checks.

2. It does not provide `rank characterEvaluationPhi = 20`. With complete ordinary
   principal rows, existing code gives the upper inclusion
   `range ordinaryPiModTwo ⊆ Nrange`, with `dim Nrange = 20`; there is no proved
   reverse containment or lower dimension for the ordinary image. The corrected
   first-20-coordinate experiment instead has exact external rank 8, not 20.
   Thus a hypothetical invertible twenty-column evaluator is not available data.

3. The obstruction is equivalent to retained modulo-square generation only for
   the particular evaluation route analyzed here. A completely different global
   Selmer/descent proof could bound the original rank without proving that same
   generation statement. The review's assertion that no weaker global statement
   can ever suffice is not accepted.

4. Its numerical count for a Minkowski-wide certificate does not match K28.
   The known bound in the project's records is approximately `1.231 × 10^68`,
   not `10^12` or `10^13`. Explicit relations for such generating ideal classes
   would prove ordinary generation, but the adviser provides no corresponding
   finite certificate and does not make this enumeration feasible. Likewise its
   purported unconditional `twoRank C ≤ 28` has no evidence in this repository.

5. The reference `The Elkies curve has rank 28 subject only to GRH` confirms the
   published conditional result, rather than an unconditional upper bound:
   https://ww2.ams.org/journals/mcom/2019-88-316/S0025-5718-2018-03348-8/
   A separately indexed public code-generation workflow was not accepted as a
   proof: the corresponding raw source was unavailable and no completed
   computation or Lean theorem was supplied.

## Current mathematical obligations

Obligation 1: genuine localized relations for every row in the existing
`K28CertifiedRowKernel.certifiedRow` family, except the scalar-tail rows whose
already-proved integral relations can also be used. Twenty-three concrete
positions are actually proved; this finite pilot is not the whole family.

Obligation 2: the genuine non-compactness/generation input. A suitable statement
inside the current route is `ker characterEvaluation = ⊥`, equivalently
surjectivity of retained localized modulo-square evaluation. The verified
transport also accepts genuine `ordinaryPiModTwo ordinaryPrime` surjectivity.
Neither is implied merely by the ordinary two-torsion lower bound.

No candidate identity for the second obligation exists. Short-ideal and bounded
pair/triple reductions, the first residual's complete factorization, and the
three large-ramified tests remain negative or incomplete experiments only.
No exact class-number hypothesis, GRH, or hidden hgen premise is added.
